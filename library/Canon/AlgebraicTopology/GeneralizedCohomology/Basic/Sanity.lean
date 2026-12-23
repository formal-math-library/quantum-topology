/-
Tests for ordinary cohomology theories on pairs and for the inclusion of excision.
-/
import Canon.AlgebraicTopology.GeneralizedCohomology.Basic
import Canon.AlgebraicTopology.GeneralizedCohomology.Multiplicative.Sanity
import Canon.AlgebraicTopology.GeneralizedCohomology.Theory.Sanity
import Canon.Lemmas.ComplementaryLemmas.Spectral.KilledProducts
import Canon.Lemmas.Topology.WeakHomotopyEquivProdInterval
import Canon.Models.SingularCohomologyHomotopy
import Mathlib.Algebra.FiveLemma

/-!
# Tests for cohomology theories on pairs

Singular cohomology is an ordinary theory with any coefficient group, and excision holds in it
for `closure U ⊆ interior B` but fails when this hypothesis is dropped.

A theory on triples restricts to one on pairs (`toPairs`), and a theory with relative products to
one that multiplies absolute classes (`ofRelative`).  So singular cohomology with the cup product
is multiplicative; with integer coefficients it is even and not periodic.  The connecting
homomorphisms determine products: in a theory that is not zero some product of two classes of degree
one is not zero (`exists_mul_ne_zero`).

The identity is a stable operation, and every operation sends zero to zero.
-/

namespace CohomologyTheorySanity

universe u

open CategoryTheory Opposite TopPair Topology

open scoped unitInterval

/-! ### The inclusion of excision -/

/-- On the subspaces the inclusion of excision has image `B \ U`. -/
theorem range_excisionMap_snd (S : TopCat.{u}) (B U : Set S) :
    Set.range (fun y =>
      (ofSubset B).map (Hom.snd (GeneralizedCohomologyTheory.excisionMap S B U) y)) = B \ U := by
  ext s
  constructor
  · rintro ⟨⟨⟨x, hx⟩, hB⟩, rfl⟩
    exact ⟨hB, hx⟩
  · rintro ⟨hB, hU⟩
    exact ⟨⟨⟨s, hU⟩, hB⟩, rfl⟩

/-- On the spaces the inclusion of excision has image the complement of `U`: it is onto exactly
when nothing is cut out. -/
theorem surjective_excisionMap_fst_iff (S : TopCat.{u}) (B U : Set S) :
    Function.Surjective (fun x => Hom.fst (GeneralizedCohomologyTheory.excisionMap S B U) x) ↔
      U = ∅ := by
  constructor
  · intro h
    ext s
    obtain ⟨⟨x, hx⟩, rfl⟩ := h s
    exact iff_of_false hx id
  · rintro rfl s
    exact ⟨⟨s, id⟩, rfl⟩

/-! ### Singular cohomology -/

/-- Singular cohomology with coefficients in a module `M` is an ordinary cohomology theory with
coefficient group `M`. -/
noncomputable def singular (R : Type u) [CommRing R] (M : ModuleCat.{u} R) :
    OrdinaryCohomologyTheory.{u} M where
  A := SingularCohomology.cohomology R M
  δ := SingularCohomology.δ R M
  homotopy n _ _ _ _ h := SingularCohomology.homotopy R M n h
  exact_left := SingularCohomology.exact_left R M
  exact_mid := SingularCohomology.exact_mid R M
  exact_right := SingularCohomology.exact_right R M
  weakEquiv n _ _ f hf := SingularCohomology.weakEquiv R M n f hf
  excision n X Y U h := SingularCohomology.excision R M n X Y U h
  additive n _ X := SingularCohomology.additive X R M n
  coeffEquiv := SingularCohomology.coeffEquiv R M
  subsingleton_coeff := SingularCohomology.subsingleton_coeff R M

/-- A theory on pairs is a theory on triples with the same groups, whose connecting homomorphism
of a triple `Z ⊆ Y ⊆ X` is the restriction `Aⁿ(Y, Z) ⟶ Aⁿ(Y)` followed by `δ` of the pair
`(X, Y)`. -/
theorem ofCohomologyTheory_δ (E : CohomologyTheory.{u}) (n : ℤ) {Z Y X : TopCat.{u}}
    (i : Z ⟶ Y) (k : Y ⟶ X) (hi : IsEmbedding i) (hk : IsEmbedding k) :
    (GeneralizedCohomologyTheory.ofCohomologyTheory E).δ n i k hi hk =
      (E.A n).map (j (TopPair.of i hi)).op ≫ (E.δ n).app (op (TopPair.of k hk)) :=
  rfl

/-- Every abelian group occurs as the coefficient group of an ordinary theory. -/
theorem nonempty_ordinary (M : Type) [AddCommGroup M] :
    Nonempty (OrdinaryCohomologyTheory.{0} M) :=
  ⟨singular ℤ (ModuleCat.of ℤ M)⟩

/-- The coefficient group is determined by the theory. -/
theorem nonempty_addEquiv_coeff {M M' : Type u} [AddCommGroup M] [AddCommGroup M']
    (T : OrdinaryCohomologyTheory.{u} M) (T' : OrdinaryCohomologyTheory.{u} M')
    (h : T.toCohomologyTheory = T'.toCohomologyTheory) : Nonempty (M ≃+ M') := by
  obtain ⟨T, c, _⟩ := T
  obtain ⟨T', c', _⟩ := T'
  subst h
  exact ⟨c.symm.trans c'⟩

/-- A value: integral singular cohomology of a point is infinite in degree `0` and trivial in
degree `1`. -/
theorem singular_point_values :
    Infinite (((singular ℤ (ModuleCat.of ℤ ℤ)).A 0).obj (op (incl.obj (TopCat.of PUnit.{1})))) ∧
      Subsingleton (((singular ℤ (ModuleCat.of ℤ ℤ)).A 1).obj
        (op (incl.obj (TopCat.of PUnit.{1})))) :=
  ⟨.of_injective _ (singular ℤ (ModuleCat.of ℤ ℤ)).coeffEquiv.symm.injective,
    (singular ℤ (ModuleCat.of ℤ ℤ)).subsingleton_coeff 1 one_ne_zero⟩

/-- A value: there is a theory in which the degree `0` group of a point is infinite. -/
theorem exists_infinite_point : ∃ E : CohomologyTheory.{0},
    Infinite ((E.A 0).obj (op (incl.obj (TopCat.of PUnit.{1})))) :=
  ⟨(singular ℤ (ModuleCat.of ℤ ℤ)).toCohomologyTheory, singular_point_values.1⟩

/-- Singular cohomology moved down by one degree is a theory on pairs whose group of a point is
non-trivial in degree `-1`. -/
theorem exists_nontrivial_point_neg_one : ∃ E : CohomologyTheory.{0},
    Nontrivial ((E.A (-1)).obj (op (incl.obj (TopCat.of PUnit.{1})))) :=
  let s := singular ℤ (ModuleCat.of ℤ ℤ)
  ⟨{  A := fun n => s.A (n + 1)
      δ := fun n => s.δ (n + 1)
      homotopy := fun n _ _ _ _ h => s.homotopy (n + 1) h
      exact_left := fun n => s.exact_left (n + 1)
      exact_mid := fun n => s.exact_mid (n + 1)
      exact_right := fun n => s.exact_right (n + 1)
      weakEquiv := fun n _ _ f h => s.weakEquiv (n + 1) f h
      excision := fun n => s.excision (n + 1)
      additive := fun n => s.additive (n + 1) },
    (SingularCohomology.coeffEquiv ℤ (ModuleCat.of ℤ ℤ)).toEquiv.nontrivial⟩

/-- Integral singular cohomology moved down by one degree is not ordinary, whatever the
coefficient group: its group of a point in degree `-1` is `ℤ`. -/
theorem not_exists_ordinary_shift (M : Type) [AddCommGroup M] :
    ¬ ∃ T : OrdinaryCohomologyTheory.{0} M, T.A =
      fun n => SingularCohomology.cohomology ℤ (ModuleCat.of ℤ ℤ) (n + 1) := by
  rintro ⟨T, h⟩
  have hs := T.subsingleton_coeff (-1) (by decide)
  have : Nontrivial ((SingularCohomology.cohomology ℤ (ModuleCat.of ℤ ℤ) (-1 + 1)).obj
      (op (incl.obj (TopCat.of PUnit.{1})))) :=
    (SingularCohomology.coeffEquiv ℤ (ModuleCat.of ℤ ℤ)).toEquiv.nontrivial
  rw [h] at hs
  exact (not_subsingleton_iff_nontrivial.2 this) hs

/-! ### Excision along the inclusion -/

/-- In singular cohomology the inclusion of excision gives isomorphisms when the closure of `U`
lies in the interior of `B`. -/
theorem isIso_singular_excisionMap (R : Type u) [CommRing R] (M : ModuleCat.{u} R) (n : ℤ)
    (S : TopCat.{u}) (B U : Set S) (h : closure U ⊆ interior B) :
    IsIso (((singular R M).A n).map (GeneralizedCohomologyTheory.excisionMap S B U).op) :=
  (singular R M).excision n S B U h

/-- Without that hypothesis it need not: cutting the point out of a point, with no subspace,
kills `H⁰(pt; ℤ) = ℤ`. -/
theorem not_isIso_singular_excisionMap :
    ¬ IsIso (((singular ℤ (ModuleCat.of ℤ ℤ)).A 0).map
      (GeneralizedCohomologyTheory.excisionMap (TopCat.of PUnit.{1}) ∅ Set.univ).op) := by
  intro h
  let A := (singular ℤ (ModuleCat.of ℤ ℤ)).A 0
  let tgt : TopPair.{0} := ofSubset (X := TopCat.of ↥((Set.univ : Set PUnit.{1})ᶜ))
    {p | p.1 ∈ (∅ : Set PUnit.{1})}
  have : Subsingleton (A.obj (op (incl.obj (TopCat.of PEmpty.{1})))) :=
    GeneralizedCohomologyTheory.subsingleton_obj_empty
      (GeneralizedCohomologyTheory.singular ℤ (ModuleCat.of ℤ ℤ)) 0
  have htgt : Subsingleton (A.obj (op tgt)) := by
    let u : tgt ⟶ incl.obj (TopCat.of PEmpty.{1}) :=
      TopPair.ofHom (TopCat.ofHom ⟨fun x => absurd trivial x.2, continuous_of_discreteTopology⟩)
        (TopCat.ofHom ⟨fun x => x.2.elim, continuous_of_discreteTopology⟩)
        (by ext x; exact x.2.elim)
    let v : incl.obj (TopCat.of PEmpty.{1}) ⟶ tgt :=
      TopPair.ofHom (TopCat.ofHom ⟨fun x => x.elim, continuous_of_discreteTopology⟩)
        (TopCat.ofHom ⟨fun x => x.elim, continuous_of_discreteTopology⟩)
        (by ext x; exact x.elim)
    have huv : u ≫ v = 𝟙 tgt := by
      apply MorphismProperty.Arrow.Hom.ext <;> ext x
      · exact x.2.elim
      · exact absurd trivial x.2
    have he : A.map v.op ≫ A.map u.op = 𝟙 _ := by
      rw [← A.map_comp, ← op_comp, huv]; exact A.map_id _
    refine ⟨fun x y => ?_⟩
    have hx := congrArg (fun q => q.hom x) he
    have hy := congrArg (fun q => q.hom y) he
    have hxy : (A.map v.op).hom x = (A.map v.op).hom y := Subsingleton.elim _ _
    exact hx.symm.trans ((congrArg (A.map u.op).hom hxy).trans hy)
  let src : TopPair.{0} := ofSubset (X := TopCat.of PUnit.{1}) ∅
  let a : incl.obj (TopCat.of PUnit.{1}) ⟶ src :=
    TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨fun x => x.elim, continuous_of_discreteTopology⟩)
      (by ext x; exact x.elim)
  let b : src ⟶ incl.obj (TopCat.of PUnit.{1}) :=
    TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨fun x => x.2.elim, continuous_of_discreteTopology⟩)
      (by ext x; exact x.2.elim)
  have hab : a ≫ b = 𝟙 _ := by
    apply MorphismProperty.Arrow.Hom.ext <;> ext x
    · exact x.elim
    · rfl
  have he : A.map b.op ≫ A.map a.op = 𝟙 _ := by
    rw [← A.map_comp, ← op_comp, hab]; exact A.map_id _
  have hsrc : Subsingleton (A.obj (op src)) :=
    (ConcreteCategory.bijective_of_isIso
      (A.map (GeneralizedCohomologyTheory.excisionMap
        (TopCat.of PUnit.{1}) ∅ Set.univ).op)).1.subsingleton
  have hpt : Subsingleton (A.obj (op (incl.obj (TopCat.of PUnit.{1})))) := by
    refine ⟨fun x y => ?_⟩
    have hx := congrArg (fun q => q.hom x) he
    have hy := congrArg (fun q => q.hom y) he
    exact hx.symm.trans ((congrArg (A.map a.op).hom (Subsingleton.elim _ _)).trans hy)
  have := singular_point_values.1
  exact not_finite (A.obj (op (incl.obj (TopCat.of PUnit.{1}))))

/-! ### Theories on triples and relative products -/

section Pairs

variable (T : GeneralizedCohomologyTheory.{u})

/-- The connecting homomorphisms of pairs, as a natural transformation. -/
def pairδ (n : ℤ) : proj₂.op ⋙ incl.op ⋙ T.A n ⟶ T.A (n + 1) where
  app P := T.pairδ n P.unop.map (isEmbedding_map _)
  naturality P Q f := T.δ_naturality n (i := TopCat.isInitialPEmpty.to _)
    (i' := TopCat.isInitialPEmpty.to _) (Topology.IsOpenEmbedding.of_isEmpty _).1
    (isEmbedding_map _) (Topology.IsOpenEmbedding.of_isEmpty _).1 (isEmbedding_map _) (𝟙 _)
    (Hom.snd f.unop) (Hom.fst f.unop) (by ext x; cases x) (Hom.w f.unop)

/-- Functoriality on a commutative square of maps of pairs. -/
theorem map_comp_map {m : ℤ} {P₁ P₂ Q₁ Q₂ : TopPair.{u}} {a : P₁ ⟶ P₂} {b : P₂ ⟶ Q₂}
    {c : P₁ ⟶ Q₁} {d : Q₁ ⟶ Q₂} (e : a ≫ b = c ≫ d) :
    ((T.A m).map a.op).hom.comp ((T.A m).map b.op).hom =
      ((T.A m).map c.op).hom.comp ((T.A m).map d.op).hom := by
  have h := congrArg (fun q : P₁ ⟶ Q₂ => ((T.A m).map q.op).hom) e
  rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp] at h
  exact h

/-- A map of pairs that induces isomorphisms of the groups of both spaces induces isomorphisms of
the groups of the pairs: the five lemma. -/
theorem bijective_map {P Q : TopPair.{u}} (f : P ⟶ Q)
    (h₁ : ∀ n, Function.Bijective ((T.A n).map (incl.map (Hom.fst f)).op).hom)
    (h₂ : ∀ n, Function.Bijective ((T.A n).map (incl.map (Hom.snd f)).op).hom) (n : ℤ) :
    Function.Bijective ((T.A (n + 1)).map f.op).hom :=
  have e : incl.map P.map ≫ incl.map (Hom.fst f) = incl.map (Hom.snd f) ≫ incl.map Q.map := by
    rw [← incl.map_comp, ← incl.map_comp, Hom.w]
  AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    ((T.A n).map (incl.map Q.map).op).hom ((pairδ T n).app (op Q)).hom
    ((T.A (n + 1)).map (j Q).op).hom ((T.A (n + 1)).map (incl.map Q.map).op).hom
    ((T.A n).map (incl.map P.map).op).hom ((pairδ T n).app (op P)).hom
    ((T.A (n + 1)).map (j P).op).hom ((T.A (n + 1)).map (incl.map P.map).op).hom
    ((T.A n).map (incl.map (Hom.fst f)).op).hom ((T.A n).map (incl.map (Hom.snd f)).op).hom _
    ((T.A (n + 1)).map (incl.map (Hom.fst f)).op).hom
    ((T.A (n + 1)).map (incl.map (Hom.snd f)).op).hom
    (map_comp_map T e) (congrArg AddCommGrpCat.Hom.hom ((pairδ T n).naturality f.op))
    (map_comp_map T (by ext x <;> first | rfl | cases x)) (map_comp_map T e)
    (T.exact_pair₂ n Q.map (isEmbedding_map Q)) (T.exact_pair₃ n Q.map (isEmbedding_map Q))
    (T.exact_pair₁ (n + 1) Q.map (isEmbedding_map Q))
    (T.exact_pair₂ n P.map (isEmbedding_map P)) (T.exact_pair₃ n P.map (isEmbedding_map P))
    (T.exact_pair₁ (n + 1) P.map (isEmbedding_map P)) (h₁ n).2 (h₂ n) (h₁ _) (h₂ _).1

/-- The pair of the cylinders `I × Y ⊆ I × X`. -/
def cylinder (P : TopPair.{u}) : TopPair.{u} :=
  TopPair.of (A := TopCat.of (I × P.snd)) (X := TopCat.of (I × P.fst))
    (TopCat.ofHom ⟨Prod.map id P.map, by fun_prop⟩) (IsEmbedding.id.prodMap (isEmbedding_map P))

/-- The projection of the cylinders. -/
def cylinderProj (P : TopPair.{u}) : cylinder P ⟶ P :=
  TopPair.ofHom (TopCat.ofHom ContinuousMap.snd) (TopCat.ofHom ContinuousMap.snd)

/-- An end of the cylinders. -/
def cylinderEnd (P : TopPair.{u}) (t : I) : P ⟶ cylinder P :=
  TopPair.ofHom (Y := cylinder P) (TopCat.ofHom ⟨fun x => (t, x), by fun_prop⟩)
    (TopCat.ofHom ⟨fun x => (t, x), by fun_prop⟩)

/-- Homotopic maps of pairs induce equal homomorphisms. -/
theorem map_eq_of_homotopic (n : ℤ) {P Q : TopPair.{u}} {f g : P ⟶ Q} (h : TopPair.Homotopic f g) :
    (T.A n).map f.op = (T.A n).map g.op := by
  obtain ⟨H⟩ := h
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
  let F : cylinder P ⟶ Q := TopPair.ofHom (X := cylinder P) (TopCat.ofHom ⟨H.fst, by fun_prop⟩)
    (TopCat.ofHom ⟨H.snd, by fun_prop⟩) (by ext x; exact (H.w_apply' _ _).symm)
  have hb : Function.Bijective ((T.A (n + 1)).map (cylinderProj P).op).hom :=
    bijective_map T _
      (fun m => (ConcreteCategory.isIso_iff_bijective _).1
        (T.weakEquiv m _ (ContinuousMap.isWeakHomotopyEquiv_snd_unitInterval P.fst)))
      (fun m => (ConcreteCategory.isIso_iff_bijective _).1
        (T.weakEquiv m _ (ContinuousMap.isWeakHomotopyEquiv_snd_unitInterval P.snd))) n
  have he : ∀ t x, ((T.A (n + 1)).map (cylinderEnd P t).op).hom
      (((T.A (n + 1)).map (cylinderProj P).op).hom x) = x := by
    intro t x
    rw [TripleSequence.map_map_apply]
    exact congrArg (fun q => q.hom x) ((T.A (n + 1)).map_id (op P))
  have hf : f = cylinderEnd P 0 ≫ F := by
    ext x
    · exact (H.snd.apply_zero x).symm
    · exact (H.fst.apply_zero x).symm
  have hg : g = cylinderEnd P 1 ≫ F := by
    ext x
    · exact (H.snd.apply_one x).symm
    · exact (H.fst.apply_one x).symm
  ext y
  obtain ⟨x, hx⟩ := hb.2 (((T.A (n + 1)).map F.op).hom y)
  rw [hf, hg]
  refine ((TripleSequence.map_map_apply T.A (n + 1) (cylinderEnd P 0) F y).symm.trans ?_).trans
    (TripleSequence.map_map_apply T.A (n + 1) (cylinderEnd P 1) F y)
  rw [← hx, he, he]

/-- A generalized cohomology theory restricts to a theory on pairs, with the same groups. -/
def toPairs : CohomologyTheory.{u} where
  A := T.A
  δ := pairδ T
  homotopy n _ _ _ _ := map_eq_of_homotopic T n
  exact_left n P := T.exact_pair₁ n P.map (isEmbedding_map P)
  exact_mid n P := T.exact_pair₂ n P.map (isEmbedding_map P)
  exact_right n P := T.exact_pair₃ n P.map (isEmbedding_map P)
  weakEquiv n _ _ f := T.weakEquiv n f
  excision n S B U h := T.excision n S B U (subset_closure.trans (h.trans interior_subset)) h
  additive := T.additive

end Pairs

/-! ### Products -/

section Products

variable (T : TopPair.MultiplicativeCohomologyTheory.{u})

/-- The isomorphism `Aⁿ(S) ⟶ Aⁿ(S, ∅)`. -/
def toEmpty (n : ℤ) (S : TopCat.{u}) :
    (T.A n).obj (op (incl.obj S)) →+ (T.A n).obj (op (ofSubset (∅ : Set S))) :=
  ((T.A n).map (emptyIso S).hom.op).hom

/-- Its inverse. -/
def ofEmpty (n : ℤ) (S : TopCat.{u}) :
    (T.A n).obj (op (ofSubset (∅ : Set S))) →+ (T.A n).obj (op (incl.obj S)) :=
  ((T.A n).map (emptyIso S).inv.op).hom

theorem toEmpty_ofEmpty (n : ℤ) (S : TopCat.{u}) (x) : toEmpty T n S (ofEmpty T n S x) = x := by
  refine (TripleSequence.map_map_apply T.A n _ _ x).trans ?_
  rw [Iso.hom_inv_id]
  exact congrArg (fun q => q.hom x) ((T.A n).map_id _)

theorem ofEmpty_toEmpty (n : ℤ) (S : TopCat.{u}) (x) : ofEmpty T n S (toEmpty T n S x) = x := by
  refine (TripleSequence.map_map_apply T.A n _ _ x).trans ?_
  rw [Iso.inv_hom_id]
  exact congrArg (fun q => q.hom x) ((T.A n).map_id _)

theorem toEmpty_map {S S' : TopCat.{u}} (f : S ⟶ S') (n : ℤ) (x : (T.A n).obj (op (incl.obj S'))) :
    toEmpty T n S (((T.A n).map (incl.map f).op).hom x) = T.absMap f n (toEmpty T n S' x) := by
  refine (TripleSequence.map_map_apply T.A n _ _ x).trans
    (Eq.trans ?_ (TripleSequence.map_map_apply T.A n _ _ x).symm)
  refine congrArg (fun q : ofSubset (∅ : Set S) ⟶ incl.obj S' => ((T.A n).map q.op).hom x) ?_
  ext y
  · exact y.2.elim
  · rfl

theorem map_ofEmpty {S S' : TopCat.{u}} (f : S ⟶ S') (n : ℤ)
    (x : (T.A n).obj (op (ofSubset (∅ : Set S')))) :
    ((T.A n).map (incl.map f).op).hom (ofEmpty T n S' x) = ofEmpty T n S (T.absMap f n x) := by
  rw [← toEmpty_ofEmpty T n S' x, ← toEmpty_map, ofEmpty_toEmpty, ofEmpty_toEmpty]

/-- A pair is isomorphic to the pair of the image of its embedding. -/
noncomputable def rangeIso (P : TopPair.{u}) : P ≅ ofSubset (Set.range P.map) where
  hom := TopPair.ofHom (𝟙 _) (TopCat.ofHom (P.isEmbedding_map.toHomeomorph : C(P.snd, _)))
  inv := TopPair.ofHom (𝟙 _) (TopCat.ofHom (P.isEmbedding_map.toHomeomorph.symm : C(_, P.snd)))
    (by
      ext y
      exact congrArg Subtype.val (P.isEmbedding_map.toHomeomorph.apply_symm_apply y))
  hom_inv_id := by
    ext y
    · exact P.isEmbedding_map.toHomeomorph.symm_apply_apply y
    · rfl
  inv_hom_id := by
    ext y
    · exact P.isEmbedding_map.toHomeomorph.apply_symm_apply y
    · rfl

/-- The product of absolute classes. -/
noncomputable def mulAbs (S : TopCat.{u}) {n m k : ℤ} (h : n + m = k) :
    (T.A n).obj (op (incl.obj S)) →+ (T.A m).obj (op (incl.obj S)) →+
      (T.A k).obj (op (incl.obj S)) :=
  (((T.absMul h).comp (toEmpty T n S)).compl₂ (toEmpty T m S)).compr₂ (ofEmpty T k S)

/-- The product of a class of a pair with a class of its space. -/
noncomputable def pairMul (P : TopPair.{u}) {n m k : ℤ} (h : n + m = k)
    (z : (T.A n).obj (op P)) (y : (T.A m).obj (op (incl.obj P.fst))) : (T.A k).obj (op P) :=
  ((T.A k).map (rangeIso P).hom.op).hom (T.mul (admitsProduct_empty_right _) (Set.union_empty _) h
    (((T.A n).map (rangeIso P).inv.op).hom z) (toEmpty T m P.fst y))

theorem map_pairMul {S P : TopPair.{u}} (f : S ⟶ P) {n m k : ℤ} (h : n + m = k)
    (z : (T.A n).obj (op P)) (y : (T.A m).obj (op (incl.obj P.fst))) :
    ((T.A k).map f.op).hom (pairMul T P h z y) =
      pairMul T S h (((T.A n).map f.op).hom z) (((T.A m).map (incl.map (Hom.fst f)).op).hom y) := by
  have hf : Set.MapsTo (Hom.fst f) (Set.range S.map) (Set.range P.map) := by
    rintro _ ⟨s, rfl⟩
    exact ⟨Hom.snd f s, congrArg (fun q => q.hom s) (Hom.w f)⟩
  have e₁ : f ≫ (rangeIso P).hom = (rangeIso S).hom ≫ subsetMap (Hom.fst f) hf := by
    ext y
    · exact Subtype.ext (congrArg (fun q => q.hom y) (Hom.w f))
    · rfl
  have e₂ : (rangeIso S).inv ≫ f = subsetMap (Hom.fst f) hf ≫ (rangeIso P).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← e₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hz : ((T.A n).map (subsetMap (Hom.fst f) hf).op).hom
      (((T.A n).map (rangeIso P).inv.op).hom z) =
      ((T.A n).map (rangeIso S).inv.op).hom (((T.A n).map f.op).hom z) := by
    rw [TripleSequence.map_map_apply, ← e₂, ← TripleSequence.map_map_apply]
  refine (TripleSequence.map_map_apply T.A k f _ _).trans ?_
  rw [e₁]
  refine (TripleSequence.map_map_apply T.A k _ _ _).symm.trans (congrArg _ ?_)
  refine (T.map_mul (Hom.fst f) (admitsProduct_empty_right _) _ (Set.union_empty _) _ h hf
    (Set.mapsTo_empty _ _) hf _ _).trans ?_
  rw [hz]
  exact congrArg _ (toEmpty_map T (Hom.fst f) m y).symm

theorem j_pairMul (P : TopPair.{u}) {n m k : ℤ} (h : n + m = k)
    (z : (T.A n).obj (op P)) (y : (T.A m).obj (op (incl.obj P.fst))) :
    ((T.A k).map (j P).op).hom (pairMul T P h z y) =
      mulAbs T P.fst h (((T.A n).map (j P).op).hom z) y := by
  have e₁ : j P ≫ (rangeIso P).hom = (emptyIso P.fst).inv ≫
      subsetMap (𝟙 _) (Set.mapsTo_empty _ (Set.range P.map)) := by
    ext y
    · exact y.elim
    · rfl
  have e₂ : (emptyIso P.fst).hom ≫ j P =
      subsetMap (𝟙 _) (Set.mapsTo_empty _ (Set.range P.map)) ≫ (rangeIso P).inv := by
    ext y
    · exact y.2.elim
    · rfl
  have e₃ : subsetMap (𝟙 P.fst) (Set.mapsTo_empty _ ∅) = 𝟙 (ofSubset ∅) := by
    ext y
    · exact y.2.elim
    · rfl
  refine (TripleSequence.map_map_apply T.A k (j P) _ _).trans ?_
  rw [e₁]
  refine (TripleSequence.map_map_apply T.A k _ _ _).symm.trans (congrArg (ofEmpty T k P.fst) ?_)
  refine (T.map_mul (𝟙 P.fst) (admitsProduct_empty_left ∅) _ (Set.union_empty _) _ h
    (Set.mapsTo_empty _ _) (Set.mapsTo_empty _ _) _ _ _).trans ?_
  refine congrArg₂ (fun a b => T.absMul h a b) ?_ ?_
  · refine (TripleSequence.map_map_apply T.A n _ _ z).trans ?_
    rw [← e₂]
    exact (TripleSequence.map_map_apply T.A n _ _ z).symm
  · rw [e₃]
    exact congrArg (fun q => q.hom (toEmpty T m P.fst y)) ((T.A m).map_id _)

/-- The connecting homomorphism of a pair is linear: `δ(x · i*(y)) = δ(x) · y`. -/
theorem pairδ_mul (P : TopPair.{u}) {n m k : ℤ} (h : n + m = k) (h' : n + 1 + m = k + 1)
    (x : (T.A n).obj (op (incl.obj P.snd))) (y : (T.A m).obj (op (incl.obj P.fst))) :
    ((pairδ T.toGeneralizedCohomologyTheory k).app (op P)).hom
        (mulAbs T P.snd h x (((T.A m).map (incl.map P.map).op).hom y)) =
      pairMul T P h' (((pairδ T.toGeneralizedCohomologyTheory n).app (op P)).hom x) y := by
  let Y : Set P.fst := Set.range P.map
  let i : TopCat.of Y ⟶ P.fst := (ofSubset Y).map
  let g : P.snd ⟶ TopCat.of Y := Hom.snd (rangeIso P).hom
  let g' : TopCat.of Y ⟶ P.snd := Hom.snd (rangeIso P).inv
  have hgg' : g ≫ g' = 𝟙 _ := congrArg (fun q => Hom.snd q) (rangeIso P).hom_inv_id
  have hgi : g ≫ i = P.map := rfl
  -- the connecting homomorphism of `P` is that of the image
  have hδ (n : ℤ) (u : (T.A n).obj (op (ofSubset (∅ : Set (TopCat.of Y))))) :
      ((pairδ T.toGeneralizedCohomologyTheory n).app (op P)).hom
          (((T.A n).map (incl.map g).op).hom (ofEmpty T n _ u)) =
        ((T.A (n + 1)).map (rangeIso P).hom.op).hom
          ((T.δ n (ofSubset (∅ : Set (TopCat.of Y))).map (ofSubset Y).map
            (isEmbedding_map _) (isEmbedding_map _)).hom u) := by
    have e := T.δ_naturality n (i := TopCat.isInitialPEmpty.to P.snd) (k := P.map)
      (i' := (ofSubset (∅ : Set (TopCat.of Y))).map) (k' := (ofSubset Y).map)
      (Topology.IsOpenEmbedding.of_isEmpty _).1 (isEmbedding_map _) (isEmbedding_map _)
      (isEmbedding_map _) (TopCat.isInitialPEmpty.to _) g (𝟙 _) (by ext y; exact y.elim) rfl
    refine Eq.trans (congrArg _ ?_) (congrArg (fun q => q.hom u) e)
    refine (TripleSequence.map_map_apply T.A n _ _ u).trans ?_
    congr 4
  let v := toEmpty T m P.fst y
  let u := toEmpty T n (TopCat.of Y) (((T.A n).map (incl.map g').op).hom x)
  have hgu : T.absMap g n u = toEmpty T n P.snd x := by
    refine (toEmpty_map T g n _).symm.trans (congrArg (toEmpty T n P.snd) ?_)
    refine (TripleSequence.map_map_apply T.A n _ _ x).trans ?_
    rw [← incl.map_comp, hgg', incl.map_id]
    exact congrArg (fun q => q.hom x) ((T.A n).map_id _)
  have hx : ((T.A n).map (incl.map g).op).hom (ofEmpty T n _ u) = x := by
    rw [map_ofEmpty, hgu, ofEmpty_toEmpty]
  have hgv : T.absMap g m (T.absMap i m v) =
      toEmpty T m P.snd (((T.A m).map (incl.map P.map).op).hom y) := by
    rw [toEmpty_map]
    refine (TripleSequence.map_map_apply T.A m _ _ v).trans ?_
    congr 4
  have hxy : mulAbs T P.snd h x (((T.A m).map (incl.map P.map).op).hom y) =
      ((T.A k).map (incl.map g).op).hom (ofEmpty T k _ (T.absMul h u (T.absMap i m v))) := by
    rw [map_ofEmpty, T.absMap_absMul, hgu, hgv]
    rfl
  rw [hxy, hδ k]
  refine congrArg _ ?_
  refine (T.δ_mul Y h h' _ (admitsProduct_empty_right Y) _ (Set.union_empty Y) _ u v).trans ?_
  refine congrArg (fun z => T.mul (admitsProduct_empty_right Y) (Set.union_empty Y) h' z v) ?_
  have hu := hδ n u
  rw [hx] at hu
  rw [hu]
  refine Eq.symm ((TripleSequence.map_map_apply T.A (n + 1) _ _ _).trans ?_)
  rw [Iso.inv_hom_id]
  exact congrArg (fun q => AddCommGrpCat.Hom.hom q _) ((T.A (n + 1)).map_id (op (ofSubset Y)))

/-- A theory with relative products multiplies the classes of spaces: the products of absolute
classes make it a multiplicative theory in the present sense. -/
noncomputable def ofRelative : _root_.MultiplicativeCohomologyTheory.{u} where
  toCohomologyTheory := toPairs T.toGeneralizedCohomologyTheory
  mul S n m k h := mulAbs T S h
  one S := ofEmpty T 0 S (T.one S)
  one_mul S n h (x : (T.A n).obj (op (incl.obj S))) := by
    change ofEmpty T n S
      (T.absMul h (toEmpty T 0 S (ofEmpty T 0 S (T.one S))) (toEmpty T n S x)) = x
    rw [toEmpty_ofEmpty, T.one_absMul, ofEmpty_toEmpty]
  mul_one S n h (x : (T.A n).obj (op (incl.obj S))) := by
    change ofEmpty T n S
      (T.absMul h (toEmpty T n S x) (toEmpty T 0 S (ofEmpty T 0 S (T.one S)))) = x
    rw [toEmpty_ofEmpty, T.absMul_one, ofEmpty_toEmpty]
  mul_assoc S n m l nm ml k h₁ h₂ h₃ h₄ x y z := by
    change ofEmpty T k S (T.absMul h₂ (toEmpty T nm S (ofEmpty T nm S (T.absMul h₁ _ _))) _) =
      ofEmpty T k S (T.absMul h₄ _ (toEmpty T ml S (ofEmpty T ml S (T.absMul h₃ _ _))))
    rw [toEmpty_ofEmpty, toEmpty_ofEmpty, T.absMul_assoc]
  mul_comm S n m k h h' x y :=
    (congrArg (ofEmpty T k S) (T.absMul_comm h h' _ _)).trans (map_zsmul _ _ _)
  map_mul {S S'} f n m k h (x : (T.A n).obj (op (incl.obj S')))
      (y : (T.A m).obj (op (incl.obj S'))) :=
    (map_ofEmpty T f k _).trans (congrArg (ofEmpty T k S) ((T.absMap_absMul f h _ _).trans
      (congrArg₂ (fun a b => T.absMul h a b) (toEmpty_map T f n x).symm
        (toEmpty_map T f m y).symm)))
  map_one f := (map_ofEmpty T f 0 _).trans (congrArg _ (T.absMap_one f))
  δ_mul {P Q} f n m k h h' x y z hz := by
    refine ⟨pairMul T Q h' z y, (map_pairMul T f h' z y).trans ?_, j_pairMul T Q h' z y⟩
    refine (congrArg (fun w => pairMul T P h' w _) hz).trans ((pairδ_mul T P h h' x _).symm.trans ?_)
    exact congrArg (fun q => ((pairδ T.toGeneralizedCohomologyTheory k).app (op P)).hom
      (mulAbs T P.snd h x q)) (TripleSequence.map_map_apply T.A m _ _ y)

/-- The products of absolute classes are the given ones. -/
theorem toEmpty_mul (S : TopCat.{u}) {n m k : ℤ} (h : n + m = k)
    (x : (T.A n).obj (op (incl.obj S))) (y : (T.A m).obj (op (incl.obj S))) :
    toEmpty T k S ((ofRelative T).mul S h x y) = T.absMul h (toEmpty T n S x) (toEmpty T m S y) :=
  toEmpty_ofEmpty T k S _

end Products

/-- The unit acts as the identity, so a theory in which it vanishes on a space has no classes
there. -/
theorem subsingleton_of_one_eq_zero (E : _root_.MultiplicativeCohomologyTheory.{u}) (S : TopCat.{u})
    (h : E.one S = 0) (n : ℤ) : Subsingleton ((E.A n).obj (op (incl.obj S))) := by
  have hz : ∀ x : (incl.op ⋙ E.A n).obj (op S), x = 0 := fun x => by
    rw [← E.one_mul S (zero_add n) x, h, map_zero]
    rfl
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- In a theory that is not zero the products of classes of nonzero degree do not all vanish: some
product of two classes of degree one is not zero. -/
theorem exists_mul_ne_zero (E : _root_.MultiplicativeCohomologyTheory.{u})
    (hE : E.one (TopCat.of PUnit) ≠ 0) : ∃ (X : TopCat.{u}) (x y : (incl.op ⋙ E.A 1).obj (op X)),
      E.mul X one_add_one_eq_two x y ≠ 0 := by
  first
  | exact ComplementaryLemmas.exists_mul_ne_zero E hE
  | -- the boundary maps of Mayer and Vietoris are linear
    have hl : ComplementaryLemmas.IsBoundaryLinear E := by
      intro X B U h n m k e e' u v
      have hE (l : ℤ) := E.excision l X B U h
      let exc := GeneralizedCohomologyTheory.excisionMap X B U
      have hi (l : ℤ) (x) : (inv ((E.A l).map exc.op)).hom (((E.A l).map exc.op).hom x) = x :=
        congrArg (fun q => q.hom x) (IsIso.hom_inv_id ((E.A l).map exc.op))
      have hi' (l : ℤ) (x) : ((E.A l).map exc.op).hom ((inv ((E.A l).map exc.op)).hom x) = x :=
        congrArg (fun q => q.hom x) (IsIso.inv_hom_id ((E.A l).map exc.op))
      obtain ⟨w, hw, hw'⟩ := E.δ_mul exc e e' u v _ (hi' (n + 1) _)
      have hw₂ := (hi (k + 1) w).symm.trans
        (congrArg (fun t => (inv ((E.A (k + 1)).map exc.op)).hom t) hw)
      rw [hw₂] at hw'
      exact hw'
    by_contra! h
    -- so all classes of degree one vanish
    have hv (Y : TopCat.{u}) (v : (incl.op ⋙ E.A 1).obj (op Y)) : v = 0 := by
      obtain ⟨w, hw, hw'⟩ := ComplementaryLemmas.exists_class_side E Y
      let p : ComplementaryLemmas.punctured Y ⟶ Y := TopCat.ofHom ⟨fun q => q.1.1, by fun_prop⟩
      let q : ComplementaryLemmas.offAxis Y ⟶ ComplementaryLemmas.punctured Y :=
        Hom.snd (GeneralizedCohomologyTheory.excisionMap (ComplementaryLemmas.punctured Y)
          (ComplementaryLemmas.offUpperAxis Y) (ComplementaryLemmas.lowerAxis Y)) ≫
            (ofSubset (ComplementaryLemmas.offUpperAxis Y)).map
      let v' := ComplementaryLemmas.pull E.toCohomologyTheory 1 q
        (ComplementaryLemmas.pull E.toCohomologyTheory 1 p v)
      have h₁ : ComplementaryLemmas.mayerVietorisBoundary E.toCohomologyTheory
          (ComplementaryLemmas.closure_lowerAxis_subset Y) 1 (E.mul _ (zero_add 1) w v') = 0 :=
        (hl (ComplementaryLemmas.closure_lowerAxis_subset Y) (zero_add 1) rfl w
          (ComplementaryLemmas.pull E.toCohomologyTheory 1 p v)).trans (h _ _ _)
      have key (r : ℝ) (hr : r ≠ 0) : ComplementaryLemmas.pull E.toCohomologyTheory 1
          (ComplementaryLemmas.offAxisSide Y r hr) v' = v :=
        (ComplementaryLemmas.pull_pull E.toCohomologyTheory 1 _ q _).trans
          ((ComplementaryLemmas.pull_pull E.toCohomologyTheory 1 _ p v).trans
            (congrArg (fun q => q.hom v) ((incl.op ⋙ E.A 1).map_id (op Y))))
      have h₂ := ComplementaryLemmas.pull_side_eq E.toCohomologyTheory 1 Y _ h₁
      have hm (r : ℝ) (hr : r ≠ 0) : ComplementaryLemmas.pull E.toCohomologyTheory 1
          (ComplementaryLemmas.offAxisSide Y r hr) (E.mul _ (zero_add 1) w v') =
            E.mul Y (zero_add 1) (ComplementaryLemmas.pull E.toCohomologyTheory 0
              (ComplementaryLemmas.offAxisSide Y r hr) w) v :=
        (E.map_mul (ComplementaryLemmas.offAxisSide Y r hr) (zero_add 1) w v').trans
          (congrArg (fun t => E.mul Y (zero_add 1) (ComplementaryLemmas.pull E.toCohomologyTheory 0
            (ComplementaryLemmas.offAxisSide Y r hr) w) t) (key r hr))
      have h₃ := (hm _ _).symm.trans (h₂.trans (hm _ _))
      have hz : E.mul Y (zero_add 1) 0 v = 0 := by
        rw [map_zero]
        rfl
      have c₁ := (congrArg (fun t => E.mul Y (zero_add 1) t v) hw).trans
        (E.one_mul Y (zero_add 1) v)
      have c₀ := (congrArg (fun t => E.mul Y (zero_add 1) t v) hw').trans hz
      first
      | exact c₁.symm.trans (h₃.trans c₀)
      | exact c₁.symm.trans (h₃.symm.trans c₀)
    obtain ⟨w, hw, hw'⟩ := ComplementaryLemmas.exists_class_side E (TopCat.of PUnit)
    have h₂ := ComplementaryLemmas.pull_side_eq E.toCohomologyTheory 0 (TopCat.of PUnit) w (hv _ _)
    first
    | exact hE (hw.symm.trans (h₂.trans hw'))
    | exact hE (hw.symm.trans (h₂.symm.trans hw'))

/-- In integral singular cohomology with the cup product, twice the unit class of a point is not
zero. -/
theorem two_nsmul_singular_one_ne_zero :
    2 • (ofRelative (TopPair.MultiplicativeCohomologyTheory.singular.{0} ℤ)).one
      (TopCat.of PUnit.{1}) ≠ 0 := by
  let T := TopPair.MultiplicativeCohomologyTheory.singular.{0} ℤ
  refine fun h => two_ne_zero (α := ℤ) ?_
  have h' := (congrArg (toEmpty T 0 (TopCat.of PUnit.{1})) h).trans (map_zero _)
  exact_mod_cast TopPair.MultiplicativeCohomologyTheory.natCast_eq_zero_of_nsmul_singular_one ℤ 2
    (((congrArg (2 • ·) (toEmpty_ofEmpty T 0 _ _)).symm.trans (map_nsmul _ 2 _).symm).trans h')

/-- There is a theory in which twice the unit class of a point is not zero. -/
theorem exists_two_nsmul_one_ne_zero : ∃ E : _root_.MultiplicativeCohomologyTheory.{0},
    2 • E.one (TopCat.of PUnit.{1}) ≠ 0 :=
  ⟨_, two_nsmul_singular_one_ne_zero⟩

/-- Integral singular cohomology is even, and it is not periodic, as its group of a point in
degree `-2` vanishes. -/
theorem exists_isEven_not_isPeriodic : ∃ E : _root_.MultiplicativeCohomologyTheory.{0},
    E.IsEven ∧ ¬ E.IsPeriodic := by
  refine ⟨ofRelative (TopPair.MultiplicativeCohomologyTheory.singular.{0} ℤ), fun i hi =>
    SingularCohomology.subsingleton_coeff ℤ (ModuleCat.of ℤ ℤ) i fun h => ?_, ?_⟩
  · rw [h] at hi
    exact absurd hi (by decide)
  · rintro ⟨b, c, h, -⟩
    have hb : b = 0 :=
      (SingularCohomology.subsingleton_coeff ℤ (ModuleCat.of ℤ ℤ) (-2) (by decide)).elim _ _
    refine two_nsmul_singular_one_ne_zero ?_
    rw [← h, hb, map_zero]
    exact nsmul_zero 2

/-- Integral singular cohomology moved down by one degree carries no products with a unit: its
group of a point vanishes in degree `0`, where the unit is, and not in degree `-1`. -/
theorem not_exists_multiplicative_shift : ¬ ∃ E : _root_.MultiplicativeCohomologyTheory.{0}, E.A =
    fun n => SingularCohomology.cohomology ℤ (ModuleCat.of ℤ ℤ) (n + 1) := by
  rintro ⟨E, h⟩
  have h₀ : Subsingleton ((E.A 0).obj (op (incl.obj (TopCat.of PUnit.{1})))) := by
    rw [h]
    exact SingularCohomology.subsingleton_coeff ℤ (ModuleCat.of ℤ ℤ) 1 one_ne_zero
  have hs := subsingleton_of_one_eq_zero E (TopCat.of PUnit.{1}) (h₀.elim _ _) (-1)
  rw [h] at hs
  have : Nontrivial ((SingularCohomology.cohomology ℤ (ModuleCat.of ℤ ℤ) (-1 + 1)).obj
      (op (incl.obj (TopCat.of PUnit.{1})))) :=
    (SingularCohomology.coeffEquiv ℤ (ModuleCat.of ℤ ℤ)).toEquiv.nontrivial
  exact (not_subsingleton_iff_nontrivial.2 this) hs

/-! ### Stable operations -/

/-- The identity of a theory is an operation of degree zero. -/
def idOperation (E : CohomologyTheory.{u}) : StableOperation E E 0 where
  φ q k h P x := (show q = k by omega) ▸ x
  natural q k h P Q f x := by
    obtain rfl : q = k := by omega
    rfl
  comm_δ q k h h' P x := by
    obtain rfl : q = k := by omega
    rfl

/-- An operation need not change signs: in integral singular cohomology the identity is one, and
some connecting homomorphism has a value that is not killed by two. -/
theorem exists_stableOperation_id : ∃ (E : CohomologyTheory.{0}) (O : StableOperation E E 0)
    (P : TopPair.{0}) (u : (E.A 0).obj (op (incl.obj P.snd))),
    (∀ (q : ℤ) (Q : TopPair.{0}) (x : (E.A q).obj (op Q)), O.φ q q (add_zero q) Q x = x) ∧
      2 • ((E.δ 0).app (op P)).hom u ≠ 0 := by
  obtain ⟨u, hu⟩ := TopPair.MultiplicativeCohomologyTheory.exists_two_nsmul_singular_δ_ne_zero
  let T := TopPair.GeneralizedCohomologyTheory.singular.{0} ℤ (ModuleCat.of ℤ ℤ)
  refine ⟨toPairs T, idOperation _, ofSubset ({0, 1} : Set (TopCat.of ℝ)),
    ((T.A 0).map (j (ofSubset (∅ : Set (TopCat.of ↥({0, 1} : Set (TopCat.of ℝ)))))).op).hom u,
    fun q Q x => rfl, fun h => hu ?_⟩
  refine Eq.trans ?_ h
  exact congrArg (fun q => 2 • q.hom u) (T.δ_eq_map_comp_pairδ 0 _ _ _ _)

/-- An operation sends zero to zero, though it need not be additive. -/
theorem stableOperation_zero {E F : CohomologyTheory.{u}} {n : ℤ} (O : StableOperation E F n)
    (q k : ℤ) (h : q + n = k) (X : TopCat.{u}) : O.φ q k h (incl.obj X) 0 = 0 := by
  have hs : Subsingleton ((F.A k).obj (op (diag.obj X))) :=
    (GeneralizedCohomologyTheory.ofCohomologyTheory F).subsingleton_obj_diag k X
  have := O.natural q k h (j (diag.obj X)) 0
  rw [map_zero] at this
  exact this.trans ((congrArg _ (hs.elim _ 0)).trans (map_zero _))

end CohomologyTheorySanity

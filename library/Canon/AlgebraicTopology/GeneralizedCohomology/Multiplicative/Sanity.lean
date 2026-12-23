/-
Tests for multiplicative cohomology theories.
-/
import Canon.AlgebraicTopology.GeneralizedCohomology.Multiplicative
import Canon.AlgebraicTopology.GeneralizedCohomology.Theory.Sanity
import Canon.Models.SingularCupTheory
import Mathlib.Algebra.DirectSum.Ring

/-!
# Tests for `TopPair.MultiplicativeCohomologyTheory`

* The maps of pairs: `subsetMap_fst` and `subsetMap_snd_apply` say what `TopPair.subsetMap` is
  on the spaces and on the subspaces; `subsetMap_id` and `subsetMap_comp` say that it respects
  identities and composites.
* The pairs of subsets that have a product: an empty subset goes with every subset
  (`admitsProduct_empty_left`, `admitsProduct_empty_right`), two open subsets go together
  (`admitsProduct_of_isOpen`, `admitsProduct_Ioo_real`), the condition is symmetric
  (`AdmitsProduct.symm`) and stable under preimages (`AdmitsProduct.preimage`); two points of
  the real line do not go together (`not_admitsProduct_singleton_real`), nor do an open interval
  and a point (`not_admitsProduct_Ioo_singleton_real`).
* The graded ring of a space, for every multiplicative cohomology theory: with the products
  `absMul` for `Y = Z = ∅` the groups `Aⁿ(X)` form a graded ring in the sense of Mathlib
  (`gradedRing`), which is graded commutative (`absMul_comm`), so that the square of a class of
  odd degree is killed by `2` (`two_nsmul_absMul_self_of_odd`); `A⁰(X)` is a commutative ring
  (`commRing`); the maps `f*` are multiplicative and preserve `1` (`absMap_absMul`,
  `absMap_one`, `ringHom`); the unit is determined by the products
  (`eq_one_of_forall_absMul_eq`).
* The relative products: restriction to `A*(X)` is multiplicative (`restrict_mul`), and if two
  open subsets `Y` and `Z` cover `X`, the product of a class from `A*(X, Y)` and a class from
  `A*(X, Z)` is zero in `A*(X)` (`absMul_restrict_eq_zero`).
* The unit: if `1 = 0` in `A⁰(X)` then all groups `Aⁿ(X, Y)` are trivial
  (`subsingleton_of_one_eq_zero`); the same holds if `A⁰(X)` is divisible and all its elements
  have finite order (`subsingleton_of_divisible_of_torsion`).
* Singular cohomology with coefficients in a commutative ring `R`, with the cup product, is a
  multiplicative cohomology theory (`singular`, over `GeneralizedCohomologyTheory.singular`):
  the example of the source.  Its unit is not zero on a non-empty space if `R` is not trivial
  (`singular_one_ne_zero`), and no multiple of the unit of a non-empty space vanishes for
  integer coefficients (`natCast_eq_zero_of_nsmul_singular_one`).  Hence in some theory the unit
  is not killed by `2` (`exists_two_nsmul_one_ne_zero`), and some connecting homomorphism is not
  killed by `2` (`exists_two_nsmul_δ_ne_zero`, `exists_two_nsmul_singular_δ_ne_zero`, from
  `GeneralizedCohomologyTheory.exists_nsmul_δ_ne_zero` for the two points `0` and `1` of the
  real line): the signs in graded commutativity and in the compatibility with the connecting
  homomorphisms cannot be changed.  The group `H¹(ℝ, {0, 1}; ℤ)` is not zero
  (`exists_singular_ne_zero`), and the unit acts on it from both sides by maps that are not zero
  (`exists_one_mul_ne_zero`, `exists_mul_one_ne_zero`), though the two points do not form an
  open subset: the products with an empty subset on either side are part of the structure.
* The zero theory is multiplicative (`zero`, with `zero_one`): the trivial example.
* A cohomology theory that is not multiplicative: singular cohomology with coefficients in
  `ℚ/ℤ` carries no such products (`not_exists_toGeneralizedCohomologyTheory_eq_singular`).
-/

namespace TopPair

open CategoryTheory Opposite Topology

universe u

/-! ### The maps of pairs -/

section Maps

variable {X'' X' X : TopCat.{u}}

/-- The map of pairs given by `f` is `f` on the spaces. -/
theorem subsetMap_fst (f : X' ⟶ X) {Y' : Set X'} {Y : Set X} (h : Set.MapsTo f Y' Y) :
    Hom.fst (subsetMap f h) = f :=
  rfl

/-- The map of pairs given by `f` sends a point `y` of the subspace `Y'` to `f y`. -/
theorem subsetMap_snd_apply (f : X' ⟶ X) {Y' : Set X'} {Y : Set X} (h : Set.MapsTo f Y' Y)
    (y : ↥Y') : Subtype.val (p := (· ∈ Y)) (Hom.snd (subsetMap f h) y) = f y.1 :=
  rfl

/-- The map of pairs given by the identity is the identity. -/
theorem subsetMap_id {Y : Set X} (h : Set.MapsTo (𝟙 X : X ⟶ X) Y Y) :
    subsetMap (𝟙 X) h = 𝟙 (ofSubset Y) := by
  ext x <;> rfl

/-- The map of pairs given by a composite is the composite of the maps of pairs. -/
theorem subsetMap_comp (g : X'' ⟶ X') (f : X' ⟶ X) {Y'' : Set X''} {Y' : Set X'} {Y : Set X}
    (hg : Set.MapsTo g Y'' Y') (hf : Set.MapsTo f Y' Y) (hgf : Set.MapsTo (g ≫ f) Y'' Y) :
    subsetMap (g ≫ f) hgf = subsetMap g hg ≫ subsetMap f hf := by
  ext x <;> rfl

end Maps

/-! ### The pairs of subsets that have a product -/

section Admits

variable {X : TopCat.{u}}

/-- The empty subset and any subset have a product. -/
theorem admitsProduct_empty_left (Z : Set X) : AdmitsProduct ∅ Z :=
  Or.inr (Or.inl rfl)

/-- Any subset and the empty subset have a product. -/
theorem admitsProduct_empty_right (Y : Set X) : AdmitsProduct Y ∅ :=
  Or.inr (Or.inr rfl)

/-- Two open subsets have a product. -/
theorem admitsProduct_of_isOpen {Y Z : Set X} (hY : IsOpen Y) (hZ : IsOpen Z) :
    AdmitsProduct Y Z :=
  Or.inl ⟨hY, hZ⟩

/-- The condition is symmetric. -/
theorem AdmitsProduct.symm {Y Z : Set X} (h : AdmitsProduct Y Z) : AdmitsProduct Z Y :=
  h.elim (fun h => Or.inl ⟨h.2, h.1⟩) fun h => Or.inr h.symm

/-- The condition is stable under preimages: the triple `(X', f⁻¹(Y), f⁻¹(Z))` is again of the
kind that has a product. -/
theorem AdmitsProduct.preimage {X' : TopCat.{u}} (f : X' ⟶ X) {Y Z : Set X}
    (h : AdmitsProduct Y Z) : AdmitsProduct (f ⁻¹' Y) (f ⁻¹' Z) := by
  rcases h with ⟨hY, hZ⟩ | rfl | rfl
  · exact Or.inl ⟨hY.preimage f.hom.continuous, hZ.preimage f.hom.continuous⟩
  · exact Or.inr (Or.inl Set.preimage_empty)
  · exact Or.inr (Or.inr Set.preimage_empty)

/-- Two points of the real line have no product: they are neither open nor empty. -/
theorem not_admitsProduct_singleton_real :
    ¬AdmitsProduct (X := TopCat.of ℝ) {(0 : ℝ)} {(1 : ℝ)} := by
  rintro (⟨h, -⟩ | h | h)
  · exact not_isOpen_singleton (0 : ℝ) h
  · exact Set.singleton_ne_empty _ h
  · exact Set.singleton_ne_empty _ h

/-- An open interval and a point of the real line have no product: only one of them is open,
and neither is empty. -/
theorem not_admitsProduct_Ioo_singleton_real :
    ¬AdmitsProduct (X := TopCat.of ℝ) (Set.Ioo (0 : ℝ) 1) {(5 : ℝ)} := by
  rintro (⟨-, h⟩ | h | h)
  · exact not_isOpen_singleton (5 : ℝ) h
  · exact (Set.nonempty_Ioo.2 zero_lt_one).ne_empty h
  · exact Set.singleton_ne_empty _ h

/-- Two open intervals of the real line have a product. -/
theorem admitsProduct_Ioo_real :
    AdmitsProduct (X := TopCat.of ℝ) (Set.Ioo (0 : ℝ) 1) (Set.Ioo (1 : ℝ) 2) :=
  Or.inl ⟨isOpen_Ioo, isOpen_Ioo⟩

end Admits

/-! ### Two pairs -/

/-- The pair `(X, ∅)` of the empty subset is isomorphic to the pair `TopPair.incl.obj X`. -/
def emptyIso (X : TopCat.{u}) : ofSubset (∅ : Set X) ≅ incl.obj X where
  hom := TopPair.ofHom (𝟙 X) (TopCat.ofHom ⟨fun y => y.2.elim, continuous_of_discreteTopology⟩)
    (by ext y; exact y.2.elim)
  inv := j (ofSubset (∅ : Set X))
  hom_inv_id := by
    ext y
    · exact y.2.elim
    · rfl
  inv_hom_id := by
    ext y
    · exact y.elim
    · rfl

/-- The pair `(X, X)` of the whole space is isomorphic to the pair `TopPair.diag.obj X`. -/
def univIso (X : TopCat.{u}) : ofSubset (Set.univ : Set X) ≅ diag.obj X where
  hom := TopPair.ofHom (𝟙 X) (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
  inv := TopPair.ofHom (𝟙 X)
    (TopCat.ofHom ⟨fun x => ⟨x, Set.mem_univ x⟩, continuous_id.subtype_mk _⟩)
  hom_inv_id := by ext y <;> rfl
  inv_hom_id := by ext y <;> rfl

/-- The groups `Aⁿ(X, X)` of a generalized cohomology theory are trivial. -/
theorem GeneralizedCohomologyTheory.subsingleton_obj_univ (T : GeneralizedCohomologyTheory.{u})
    (n : ℤ) (X : TopCat.{u}) :
    Subsingleton ((T.A n).obj (op (ofSubset (Set.univ : Set X)))) := by
  have := T.subsingleton_obj_diag n X
  exact ((T.A n).mapIso (univIso X).op).addCommGroupIsoToAddEquiv.toEquiv.symm.subsingleton

/-! ### The zero theory -/

private theorem exact_punit {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Subsingleton B] [Subsingleton C] (f : A → B) (g : B → C) : Function.Exact f g := fun _ =>
  ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩

/-- The zero theory: all groups `Aⁿ(X, Y)` are trivial. -/
def GeneralizedCohomologyTheory.zero : GeneralizedCohomologyTheory.{u} where
  A _ := (Functor.const _).obj (AddCommGrpCat.of PUnit.{u + 1})
  δ _ _ _ _ _ _ _ _ := 0
  δ_naturality := by
    intros
    ext x
    rfl
  weakEquiv _ _ _ _ _ := inferInstanceAs (IsIso (𝟙 (AddCommGrpCat.of PUnit.{u + 1})))
  exact₁ _ _ _ _ _ _ _ _ := exact_punit (B := PUnit.{u + 1}) (C := PUnit.{u + 1}) _ _
  exact₂ _ _ _ _ _ _ _ _ := exact_punit (B := PUnit.{u + 1}) (C := PUnit.{u + 1}) _ _
  exact₃ _ _ _ _ _ _ _ _ := exact_punit (B := PUnit.{u + 1}) (C := PUnit.{u + 1}) _ _
  excision _ _ _ _ _ _ := inferInstanceAs (IsIso (𝟙 (AddCommGrpCat.of PUnit.{u + 1})))
  additive _ ι _ := ⟨fun a b _ => Subsingleton.elim (α := PUnit.{u + 1}) a b,
    fun g => ⟨(0 : PUnit.{u + 1}), Subsingleton.elim (α := ι → PUnit.{u + 1}) _ g⟩⟩

/-! ### A connecting homomorphism that is not zero -/

/-- The connecting homomorphism of the two points `0` and `1` of the real line is not zero: if
`k • a ≠ 0` for an element `a` of `A⁰(pt)`, then `k • δ(u) ≠ 0` for some class `u` of degree `0`
on the two points.  Indeed a class on the two points that comes from the real line has the
same value at both, the real line being contractible, while some class `u` has the values `a`
and `0`. -/
theorem GeneralizedCohomologyTheory.exists_nsmul_δ_ne_zero (T : GeneralizedCohomologyTheory.{0})
    (k : ℕ) (a : (T.A 0).obj (op (incl.obj (TopCat.of PUnit)))) (ha : k • a ≠ 0) :
    ∃ u : (T.A 0).obj (op (ofSubset (∅ : Set (TopCat.of ↥({0, 1} : Set (TopCat.of ℝ)))))),
      k • (T.δ 0 (ofSubset (∅ : Set (TopCat.of ↥({0, 1} : Set (TopCat.of ℝ))))).map
        (ofSubset ({0, 1} : Set (TopCat.of ℝ))).map (isEmbedding_map _)
          (isEmbedding_map _)).hom u ≠ 0 := by
  classical
  let Y : Set (TopCat.of ℝ) := {0, 1}
  let S : Bool → TopCat.{0} := fun _ => TopCat.of PUnit
  let g : TopCat.of ↥Y ⟶ TopCat.of (Σ α, S α) :=
    TopCat.ofHom ⟨fun y => ⟨decide (y.1 = (1 : ℝ)), PUnit.unit⟩, continuous_of_discreteTopology⟩
  let t : ∀ α : Bool, TopCat.of PUnit ⟶ TopCat.of ↥Y := fun α =>
    TopCat.ofHom (ContinuousMap.const _ ⟨if α then (1 : ℝ) else 0, by cases α <;> simp [Y]⟩)
  have htg : ∀ α, t α ≫ g = TopCat.sigmaι S α := by
    intro α
    refine TopCat.ext fun x => Sigma.ext ?_ HEq.rfl
    cases α <;> simp [t, g, TopCat.sigmaι]
  let c : TopCat.of ℝ ⟶ TopCat.of PUnit := TopCat.ofHom (ContinuousMap.const ℝ PUnit.unit)
  have hc := (ConcreteCategory.isIso_iff_bijective _).1 (T.isIso_map_const_real 0)
  obtain ⟨y, hy⟩ := (T.additive 0 Bool S).2 fun α => if α then a else 0
  let i₀ : TopCat.of ↥(∅ : Set (TopCat.of ↥Y)) ⟶ TopCat.of ↥Y :=
    (ofSubset (∅ : Set (TopCat.of ↥Y))).map
  let k₀ : TopCat.of ↥Y ⟶ TopCat.of ℝ := (ofSubset Y).map
  have hi₀ : IsEmbedding i₀ := isEmbedding_map _
  have hk₀ : IsEmbedding k₀ := isEmbedding_map _
  let u : (T.A 0).obj (op (ofSubset (∅ : Set (TopCat.of ↥Y)))) :=
    ((T.A 0).map (emptyIso (TopCat.of ↥Y)).hom.op).hom (((T.A 0).map (incl.map g).op).hom y)
  refine ⟨u, fun hzero => ha ?_⟩
  have hδ : (T.δ 0 i₀ k₀ hi₀ hk₀).hom (k • u) = 0 :=
    (map_nsmul _ k u).trans hzero
  obtain ⟨x, hx⟩ := (T.exact₂ 0 i₀ k₀ hi₀ hk₀ (k • u)).1 hδ
  let J : incl.obj (TopCat.of ↥Y) ⟶ ofSubset (∅ : Set (TopCat.of ↥Y)) :=
    (emptyIso (TopCat.of ↥Y)).inv
  let J₂ : incl.obj (TopCat.of ℝ) ⟶ TopPair.of (i₀ ≫ k₀) (hk₀.comp hi₀) :=
    j (TopPair.of (i₀ ≫ k₀) (hk₀.comp hi₀))
  let I₁ : ofSubset (∅ : Set (TopCat.of ↥Y)) ⟶ TopPair.of (i₀ ≫ k₀) (hk₀.comp hi₀) :=
    GeneralizedCohomologyTheory.tripleIncl₁ i₀ k₀ hi₀ hk₀
  have hx' : ((T.A 0).map I₁.op).hom x = k • u := hx
  obtain ⟨b, hb⟩ := hc.2 (((T.A 0).map J₂.op).hom x)
  -- the value of `k • u` at the point `α`
  have h₁ : ∀ α, ((T.A 0).map (incl.map (t α) ≫ J).op).hom (k • u) =
      k • (if α then a else 0) := by
    intro α
    rw [map_nsmul]
    congr 1
    rw [← congrFun hy α]
    change ((T.A 0).map (incl.map (t α) ≫ J).op).hom
      (((T.A 0).map (emptyIso (TopCat.of ↥Y)).hom.op).hom (((T.A 0).map (incl.map g).op).hom y)) =
      ((T.A 0).map (incl.map (TopCat.sigmaι S α)).op).hom y
    rw [TripleSequence.map_map_apply, TripleSequence.map_map_apply, ← htg α]
    refine congrArg (fun q : incl.obj (TopCat.of PUnit) ⟶ incl.obj (TopCat.of (Σ α, S α)) =>
      ((T.A 0).map q.op).hom y) ?_
    change (incl.map (t α) ≫ (emptyIso (TopCat.of ↥Y)).inv) ≫
      (emptyIso (TopCat.of ↥Y)).hom ≫ incl.map g = _
    rw [Category.assoc, Iso.inv_hom_id_assoc, incl.map_comp]
  -- the value of a class that comes from the real line at the point `α`
  have h₂ : ∀ α, ((T.A 0).map (incl.map (t α) ≫ J).op).hom (((T.A 0).map I₁.op).hom x) = b := by
    intro α
    have e : (incl.map (t α) ≫ J) ≫ I₁ = incl.map (t α ≫ k₀) ≫ J₂ := by
      ext z <;> rfl
    rw [TripleSequence.map_map_apply, e, ← TripleSequence.map_map_apply, ← hb,
      TripleSequence.map_map_apply]
    have e' : incl.map (t α ≫ k₀) ≫ incl.map c = 𝟙 (incl.obj (TopCat.of PUnit)) :=
      (incl.map_comp _ _).symm.trans (incl.map_id _)
    rw [e']
    exact congrArg (fun q => q.hom b) ((T.A 0).map_id _)
  have hb0 : b = 0 := by
    have := (h₂ false).symm.trans ((congrArg _ hx').trans (h₁ false))
    simpa using this
  have := (h₁ true).symm.trans ((congrArg _ hx'.symm).trans (h₂ true))
  simpa [hb0] using this

namespace MultiplicativeCohomologyTheory

/-! ### The graded ring of a space -/

variable (T : MultiplicativeCohomologyTheory.{u}) {X : TopCat.{u}}

/-- The product `Aⁿ(X) × Aᵐ(X) ⟶ Aᵏ(X)`, `k = n + m`, of the groups of a space: the product
for `Y = Z = ∅`. -/
def absMul {n m k : ℤ} (hk : n + m = k) :
    (T.A n).obj (op (ofSubset (∅ : Set X))) →+ (T.A m).obj (op (ofSubset (∅ : Set X))) →+
      (T.A k).obj (op (ofSubset (∅ : Set X))) :=
  T.mul (admitsProduct_empty_left ∅) (Set.union_empty ∅) hk

/-- The product does not depend on the name of its degree. -/
theorem mul_heq {Y Z W : Set X} {n m k k' : ℤ} (h : AdmitsProduct Y Z) (hW : Y ∪ Z = W)
    (hk : n + m = k) (hk' : n + m = k') (u : (T.A n).obj (op (ofSubset Y)))
    (v : (T.A m).obj (op (ofSubset Z))) : HEq (T.mul h hW hk u v) (T.mul h hW hk' u v) := by
  subst hk
  subst hk'
  rfl

/-- The products of `A*(X)` are associative. -/
theorem absMul_assoc {n m l nm ml k : ℤ} (e₁ : n + m = nm) (e₂ : nm + l = k) (e₃ : m + l = ml)
    (e₄ : n + ml = k) (u : (T.A n).obj (op (ofSubset (∅ : Set X))))
    (v : (T.A m).obj (op (ofSubset (∅ : Set X)))) (w : (T.A l).obj (op (ofSubset (∅ : Set X)))) :
    T.absMul e₂ (T.absMul e₁ u v) w = T.absMul e₄ u (T.absMul e₃ v w) :=
  T.mul_assoc _ _ _ _ _ _ _ _ e₁ e₂ e₃ e₄ u v w

/-- `1u = u` in `A*(X)`. -/
theorem one_absMul {n : ℤ} (hk : 0 + n = n) (u : (T.A n).obj (op (ofSubset (∅ : Set X)))) :
    T.absMul hk (T.one X) u = u :=
  T.one_mul _ _ hk u

/-- `u1 = u` in `A*(X)`. -/
theorem absMul_one {n : ℤ} (hk : n + 0 = n) (u : (T.A n).obj (op (ofSubset (∅ : Set X)))) :
    T.absMul hk u (T.one X) = u :=
  T.mul_one _ _ hk u

/-- The groups `Aⁿ(X)` of a space with the products for `Y = Z = ∅` and the unit `1` form a
graded monoid in the sense of Mathlib. -/
@[reducible]
noncomputable def gradedMonoid (X : TopCat.{u}) :
    GradedMonoid.GMonoid fun n : ℤ => (T.A n).obj (op (ofSubset (∅ : Set X))) :=
  letI : GradedMonoid.GMul fun n : ℤ => (T.A n).obj (op (ofSubset (∅ : Set X))) :=
    ⟨fun u v => T.absMul rfl u v⟩
  letI : GradedMonoid.GOne fun n : ℤ => (T.A n).obj (op (ofSubset (∅ : Set X))) := ⟨T.one X⟩
  { one_mul := fun a => Sigma.ext (zero_add a.1)
      ((T.mul_heq _ _ rfl (zero_add a.1) _ _).trans (heq_of_eq (T.one_absMul _ a.2)))
    mul_one := fun a => Sigma.ext (add_zero a.1)
      ((T.mul_heq _ _ rfl (add_zero a.1) _ _).trans (heq_of_eq (T.absMul_one _ a.2)))
    mul_assoc := fun a b c => Sigma.ext (add_assoc a.1 b.1 c.1)
      ((T.mul_heq _ _ rfl (add_assoc a.1 b.1 c.1) _ _).trans
        (heq_of_eq (T.absMul_assoc rfl _ rfl rfl a.2 b.2 c.2))) }

/-- The graded ring `A*(X)`: the groups `Aⁿ(X)` of a space with the products for `Y = Z = ∅`
and the unit `1` form a graded ring in the sense of Mathlib, so that their direct sum is a
ring. -/
@[reducible]
noncomputable def gradedRing (X : TopCat.{u}) :
    DirectSum.GRing fun n : ℤ => (T.A n).obj (op (ofSubset (∅ : Set X))) :=
  { T.gradedMonoid X with
    mul_zero := fun u => map_zero _
    zero_mul := fun v => by
      change T.absMul rfl 0 v = 0
      rw [map_zero]
      rfl
    mul_add := fun u v w => map_add _ v w
    add_mul := fun u v w => by
      change T.absMul rfl (u + v) w = T.absMul rfl u w + T.absMul rfl v w
      rw [map_add]
      rfl
    natCast := fun n => n • T.one X
    natCast_zero := zero_nsmul _
    natCast_succ := fun n => succ_nsmul _ n
    intCast := fun n => n • T.one X
    intCast_ofNat := fun n => natCast_zsmul _ n
    intCast_negSucc_ofNat := fun n => negSucc_zsmul _ n }

/-- The direct sum of the groups `Aⁿ(X)` is a ring. -/
noncomputable example (X : TopCat.{u}) :
    Ring (DirectSum ℤ fun n : ℤ => (T.A n).obj (op (ofSubset (∅ : Set X)))) :=
  letI := T.gradedRing X
  inferInstance

/-- The products of `A*(X)` are graded commutative. -/
theorem absMul_comm {n m k : ℤ} (hk : n + m = k) (hk' : m + n = k)
    (u : (T.A n).obj (op (ofSubset (∅ : Set X)))) (v : (T.A m).obj (op (ofSubset (∅ : Set X)))) :
    T.absMul hk u v = ((n * m).negOnePow : ℤ) • T.absMul hk' v u :=
  T.mul_comm _ _ _ _ hk hk' u v

/-- The square of a class of odd degree is killed by `2`. -/
theorem two_nsmul_absMul_self_of_odd {n k : ℤ} (hn : Odd n) (hk : n + n = k)
    (u : (T.A n).obj (op (ofSubset (∅ : Set X)))) : 2 • T.absMul hk u u = 0 := by
  have h := T.absMul_comm hk hk u u
  rw [Int.negOnePow_odd _ (hn.mul hn)] at h
  have h' : T.absMul hk u u = -T.absMul hk u u := by
    refine h.trans ?_
    simp
  rw [two_nsmul]
  exact eq_neg_iff_add_eq_zero.1 h'

/-- The map `f* : Aⁿ(X) ⟶ Aⁿ(X')` induced by a map of spaces `f : X' ⟶ X`. -/
def absMap {X' X : TopCat.{u}} (f : X' ⟶ X) (n : ℤ) :
    (T.A n).obj (op (ofSubset (∅ : Set X))) →+ (T.A n).obj (op (ofSubset (∅ : Set X'))) :=
  ((T.A n).map (subsetMap f (Set.mapsTo_empty f ∅)).op).hom

/-- The maps `f*` are multiplicative. -/
theorem absMap_absMul {X' X : TopCat.{u}} (f : X' ⟶ X) {n m k : ℤ} (hk : n + m = k)
    (u : (T.A n).obj (op (ofSubset (∅ : Set X)))) (v : (T.A m).obj (op (ofSubset (∅ : Set X)))) :
    T.absMap f k (T.absMul hk u v) = T.absMul hk (T.absMap f n u) (T.absMap f m v) :=
  T.map_mul f _ _ _ _ hk _ _ _ u v

/-- The maps `f*` preserve the unit. -/
theorem absMap_one {X' X : TopCat.{u}} (f : X' ⟶ X) : T.absMap f 0 (T.one X) = T.one X' :=
  T.map_one f _

/-- The unit is determined by the products: an element `e` of `A⁰(X)` with `eu = u` for all `u`
in `A⁰(X)` is `1`. -/
theorem eq_one_of_forall_absMul_eq (e : (T.A 0).obj (op (ofSubset (∅ : Set X))))
    (h : ∀ u : (T.A 0).obj (op (ofSubset (∅ : Set X))), T.absMul (zero_add 0) e u = u) :
    e = T.one X :=
  (T.absMul_one _ e).symm.trans (h (T.one X))

/-- The commutative ring `A⁰(X)`. -/
@[reducible]
noncomputable def commRing (X : TopCat.{u}) :
    CommRing ((T.A 0).obj (op (ofSubset (∅ : Set X)))) :=
  { (inferInstance : AddCommGroup ((T.A 0).obj (op (ofSubset (∅ : Set X))))) with
    mul := fun u v => T.absMul (add_zero 0) u v
    one := T.one X
    mul_assoc := fun u v w => T.absMul_assoc _ _ _ _ u v w
    one_mul := fun u => T.one_absMul _ u
    mul_one := fun u => T.absMul_one _ u
    left_distrib := fun u v w => map_add _ v w
    right_distrib := fun u v w => by
      change T.absMul _ (u + v) w = T.absMul _ u w + T.absMul _ v w
      rw [map_add]
      rfl
    zero_mul := fun v => by
      change T.absMul _ 0 v = 0
      rw [map_zero]
      rfl
    mul_zero := fun u => map_zero _
    mul_comm := fun u v => by
      have h := T.absMul_comm (add_zero 0) (add_zero 0) u v
      rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul] at h
      exact h }

/-- A map of spaces `f : X' ⟶ X` induces a homomorphism of rings `A⁰(X) ⟶ A⁰(X')`. -/
noncomputable def ringHom {X' X : TopCat.{u}} (f : X' ⟶ X) :
    letI := T.commRing X
    letI := T.commRing X'
    (T.A 0).obj (op (ofSubset (∅ : Set X))) →+* (T.A 0).obj (op (ofSubset (∅ : Set X'))) :=
  letI := T.commRing X
  letI := T.commRing X'
  { toFun := T.absMap f 0
    map_one' := T.absMap_one f
    map_mul' := fun u v => T.absMap_absMul f _ u v
    map_zero' := map_zero (T.absMap f 0)
    map_add' := map_add (T.absMap f 0) }

/-- If `1 = 0` in `A⁰(X)`, then all the groups `Aⁿ(X, Y)` are trivial. -/
theorem subsingleton_of_one_eq_zero (h : T.one X = 0) (Y : Set X) (n : ℤ) :
    Subsingleton ((T.A n).obj (op (ofSubset Y))) := by
  have hz : ∀ u : (T.A n).obj (op (ofSubset Y)), u = 0 := fun u => by
    have e := T.one_mul (admitsProduct_empty_left Y) (Set.empty_union Y) (zero_add n) u
    rw [h, map_zero] at e
    exact e.symm
  exact ⟨fun u v => (hz u).trans (hz v).symm⟩

/-- If the group `A⁰(X)` is divisible and all its elements have finite order, then it is
trivial, and so are all the groups `Aⁿ(X, Y)`: a biadditive product on such a group is zero,
so that `1 = 1 · 1 = 0`. -/
theorem subsingleton_of_divisible_of_torsion
    (hd : ∀ (x : (T.A 0).obj (op (ofSubset (∅ : Set X)))) (n : ℕ), n ≠ 0 → ∃ y, n • y = x)
    (ht : ∀ x : (T.A 0).obj (op (ofSubset (∅ : Set X))), ∃ n : ℕ, n ≠ 0 ∧ n • x = 0)
    (Y : Set X) (n : ℤ) : Subsingleton ((T.A n).obj (op (ofSubset Y))) := by
  refine T.subsingleton_of_one_eq_zero ?_ Y n
  obtain ⟨k, hk, hk0⟩ := ht (T.one X)
  obtain ⟨y, hy⟩ := hd (T.one X) k hk
  calc T.one X = T.absMul (zero_add 0) (T.one X) (T.one X) := (T.one_absMul _ _).symm
    _ = T.absMul (zero_add 0) (k • y) (T.one X) := by rw [hy]
    _ = T.absMul (zero_add 0) y (k • T.one X) := by
      rw [map_nsmul, map_nsmul]
      rfl
    _ = 0 := by rw [hk0, map_zero]

/-- The restriction `Aⁿ(X, Y) ⟶ Aⁿ(X)` along the inclusion of `(X, ∅)` in `(X, Y)`. -/
def restrict (Y : Set X) (n : ℤ) :
    (T.A n).obj (op (ofSubset Y)) →+ (T.A n).obj (op (ofSubset (∅ : Set X))) :=
  ((T.A n).map (subsetMap (𝟙 X) (Set.mapsTo_empty _ Y)).op).hom

/-- The restriction of a product is the product of the restrictions. -/
theorem restrict_mul {Y Z W : Set X} {n m k : ℤ} (h : AdmitsProduct Y Z) (hW : Y ∪ Z = W)
    (hk : n + m = k) (u : (T.A n).obj (op (ofSubset Y))) (v : (T.A m).obj (op (ofSubset Z))) :
    T.restrict W k (T.mul h hW hk u v) = T.absMul hk (T.restrict Y n u) (T.restrict Z m v) :=
  T.map_mul (𝟙 X) _ h _ hW hk _ _ _ u v

/-- If two open subsets `Y` and `Z` cover the space `X`, the product in `A*(X)` of a class that
comes from `A*(X, Y)` and a class that comes from `A*(X, Z)` is zero: the product lies in the
image of `A*(X, X) = 0`. -/
theorem absMul_restrict_eq_zero {Y Z : Set X} (hY : IsOpen Y) (hZ : IsOpen Z)
    (hYZ : Y ∪ Z = Set.univ) {n m k : ℤ} (hk : n + m = k) (u : (T.A n).obj (op (ofSubset Y)))
    (v : (T.A m).obj (op (ofSubset Z))) :
    T.absMul hk (T.restrict Y n u) (T.restrict Z m v) = 0 := by
  rw [← T.restrict_mul (Or.inl ⟨hY, hZ⟩) hYZ hk u v]
  have := T.toGeneralizedCohomologyTheory.subsingleton_obj_univ k X
  rw [Subsingleton.elim (T.mul (Or.inl ⟨hY, hZ⟩) hYZ hk u v) 0, map_zero]

/-! ### Singular cohomology with the cup product -/

/-- Singular cohomology with coefficients in a commutative ring `R` is a multiplicative
cohomology theory.  The product of a class of `Hⁿ(X, Y)` and a class of `Hᵐ(X, Z)` is the class
of the cup product of cochains, which vanishes on the simplices in `Y` or in `Z`, carried to
`Hⁿ⁺ᵐ(X, Y ∪ Z)` by the theorem of small simplices; the unit is the class of the cochain with
the value `1` on every point. -/
noncomputable def singular (R : Type u) [CommRing R] : MultiplicativeCohomologyTheory.{u} where
  toGeneralizedCohomologyTheory := GeneralizedCohomologyTheory.singular R (ModuleCat.of R R)
  mul h hW hk := SingularCup.triadMul R h hW hk
  map_mul f _ _ _ _ _ _ _ _ _ h' h hW' hW hk hY hZ hfW u v :=
    SingularCup.map_triadMul R f h' h hW' hW hk hY hZ hfW u v
  mul_assoc h₁ h₂ h₃ h₄ hYZ hW hZV hW' e₁ e₂ e₃ e₄ u v w :=
    SingularCup.triadMul_assoc R h₁ h₂ h₃ h₄ hYZ hW hZV hW' e₁ e₂ e₃ e₄ u v w
  one X := SingularCup.triadOne R X
  one_mul h hW hk u := SingularCup.one_triadMul R h hW hk u
  mul_one h hW hk u := SingularCup.triadMul_one R h hW hk u
  map_one f h := SingularCup.map_triadOne R f h
  mul_comm h h' hW hW' hk hk' u v := SingularCup.triadMul_comm R h h' hW hW' hk hk' u v
  δ_mul Y _ _ _ hk hk' h h' hW hW' hi u v := SingularCup.δ_triadMul R Y hk hk' h h' hW hW' hi u v

/-- The cohomology theory under the singular theory with products is singular cohomology with
coefficients in `R`. -/
theorem singular_toGeneralizedCohomologyTheory (R : Type u) [CommRing R] :
    (singular R).toGeneralizedCohomologyTheory =
      GeneralizedCohomologyTheory.singular R (ModuleCat.of R R) :=
  rfl

/-- In singular cohomology with coefficients in `R`, a multiple `k • 1` of the unit of a
non-empty space vanishes only if `k = 0` in `R`. -/
theorem natCast_eq_zero_of_nsmul_singular_one (R : Type u) [CommRing R] {X : TopCat.{u}}
    [Nonempty X] (k : ℕ) (h : k • (singular R).one X = 0) : (k : R) = 0 :=
  SingularCup.natCast_eq_zero_of_nsmul_triadOne R k h

/-- The unit of singular cohomology with coefficients in a non-trivial ring is not zero on a
non-empty space. -/
theorem singular_one_ne_zero (R : Type u) [CommRing R] [Nontrivial R] (X : TopCat.{u})
    [Nonempty X] : (singular R).one X ≠ 0 := fun h =>
  one_ne_zero (α := R) (by
    simpa using natCast_eq_zero_of_nsmul_singular_one R 1 ((one_nsmul _).trans h))

/-- In some multiplicative cohomology theory the unit of some space is not killed by `2`:
integral singular cohomology of a point. -/
theorem exists_two_nsmul_one_ne_zero :
    ∃ (T : MultiplicativeCohomologyTheory.{0}) (X : TopCat.{0}), 2 • T.one X ≠ 0 :=
  ⟨singular ℤ, TopCat.of PUnit, fun h =>
    two_ne_zero (α := ℤ) (by exact_mod_cast natCast_eq_zero_of_nsmul_singular_one ℤ 2 h)⟩

/-- In integral singular cohomology the connecting homomorphism `δ : H⁰(Y) ⟶ H¹(ℝ, Y)` of the
two points `Y = {0, 1}` of the real line has a value that is not killed by `2`. -/
theorem exists_two_nsmul_singular_δ_ne_zero :
    ∃ u : ((singular ℤ).A 0).obj
        (op (ofSubset (∅ : Set (TopCat.of ↥({0, 1} : Set (TopCat.of ℝ)))))),
      2 • ((singular ℤ).δ 0 (ofSubset (∅ : Set (TopCat.of ↥({0, 1} : Set (TopCat.of ℝ))))).map
        (ofSubset ({0, 1} : Set (TopCat.of ℝ))).map (isEmbedding_map _)
          (isEmbedding_map _)).hom u ≠ 0 :=
  (singular ℤ).toGeneralizedCohomologyTheory.exists_nsmul_δ_ne_zero 2
    ((GeneralizedCohomologyTheory.singularPointEquiv ℤ (ModuleCat.of ℤ ℤ)).symm (1 : ℤ))
    (fun h => by
      have e := (map_nsmul (GeneralizedCohomologyTheory.singularPointEquiv ℤ (ModuleCat.of ℤ ℤ))
        2 _).symm.trans ((congrArg
          (GeneralizedCohomologyTheory.singularPointEquiv ℤ (ModuleCat.of ℤ ℤ)) h).trans
            (map_zero _))
      rw [AddEquiv.apply_symm_apply] at e
      simp at e)

/-- In some multiplicative cohomology theory the connecting homomorphism
`δ : A⁰(Y) ⟶ A¹(X, Y)` of some subset `Y` of a space `X` has a value that is not killed by `2`:
integral singular cohomology of the two points `0` and `1` of the real line. -/
theorem exists_two_nsmul_δ_ne_zero :
    ∃ (T : MultiplicativeCohomologyTheory.{0}) (X : TopCat.{0}) (Y : Set X)
      (u : (T.A 0).obj (op (ofSubset (∅ : Set (TopCat.of ↥Y))))),
      2 • (T.δ 0 (ofSubset (∅ : Set (TopCat.of ↥Y))).map (ofSubset Y).map (isEmbedding_map _)
        (isEmbedding_map _)).hom u ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_two_nsmul_singular_δ_ne_zero
  exact ⟨singular ℤ, TopCat.of ℝ, {0, 1}, u, hu⟩

/-- Integral singular cohomology of the real line relative to the two points `0` and `1` has a
class of degree `1` that is not zero. -/
theorem exists_singular_ne_zero :
    ∃ w : ((singular ℤ).A 1).obj (op (ofSubset ({0, 1} : Set (TopCat.of ℝ)))), w ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_two_nsmul_singular_δ_ne_zero
  exact ⟨_, fun h => hu ((congrArg (2 • ·) h).trans (nsmul_zero 2))⟩

/-- In some multiplicative cohomology theory the unit acts on the left by a map that is not zero
on the classes relative to a subset that is not open: integral singular cohomology of the real
line relative to the two points `0` and `1`.  The products with an empty first subset are there
for every second subset. -/
theorem exists_one_mul_ne_zero :
    ∃ (T : MultiplicativeCohomologyTheory.{0})
      (h : AdmitsProduct (∅ : Set (TopCat.of ℝ)) {0, 1})
      (w : (T.A 1).obj (op (ofSubset ({0, 1} : Set (TopCat.of ℝ))))),
      T.mul h (Set.empty_union _) (zero_add 1) (T.one (TopCat.of ℝ)) w ≠ 0 := by
  obtain ⟨w, hw⟩ := exists_singular_ne_zero
  exact ⟨singular ℤ, admitsProduct_empty_left _, w, fun h =>
    hw (((singular ℤ).one_mul (admitsProduct_empty_left _) (Set.empty_union _) (zero_add 1)
      w).symm.trans h)⟩

/-- In some multiplicative cohomology theory the unit acts on the right by a map that is not
zero on the classes relative to a subset that is not open.  The products with an empty second
subset are there for every first subset. -/
theorem exists_mul_one_ne_zero :
    ∃ (T : MultiplicativeCohomologyTheory.{0})
      (h : AdmitsProduct ({0, 1} : Set (TopCat.of ℝ)) ∅)
      (w : (T.A 1).obj (op (ofSubset ({0, 1} : Set (TopCat.of ℝ))))),
      T.mul h (Set.union_empty _) (add_zero 1) w (T.one (TopCat.of ℝ)) ≠ 0 := by
  obtain ⟨w, hw⟩ := exists_singular_ne_zero
  exact ⟨singular ℤ, admitsProduct_empty_right _, w, fun h =>
    hw (((singular ℤ).mul_one (admitsProduct_empty_right _) (Set.union_empty _) (add_zero 1)
      w).symm.trans h)⟩

/-! ### The trivial example -/

/-- The zero theory is multiplicative, with `1 = 0`: the trivial example. -/
def zero : MultiplicativeCohomologyTheory.{u} :=
  { GeneralizedCohomologyTheory.zero with
    mul := fun _ _ _ => 0
    map_mul := by intros; exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
    mul_assoc := by intros; exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
    one := fun _ => (0 : PUnit.{u + 1})
    one_mul := by intros; exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
    mul_one := by intros; exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
    map_one := by intros; exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
    mul_comm := by intros; exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
    δ_mul := by intros; exact Subsingleton.elim (α := PUnit.{u + 1}) _ _ }

/-- In the zero theory `1 = 0`. -/
theorem zero_one (X : TopCat.{u}) : zero.one X = 0 :=
  rfl

/-! ### A cohomology theory that is not multiplicative -/

private theorem exists_nsmul_eq_mk (x : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) (n : ℕ)
    (hn : n ≠ 0) : ∃ y : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ), n • y = x := by
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    refine ⟨((r / n : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)), ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_div_cancel₀ r (Nat.cast_ne_zero.2 hn)]

private theorem exists_nsmul_eq_zero (x : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :
    ∃ n : ℕ, n ≠ 0 ∧ n • x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    refine ⟨r.den, r.den_ne_zero, ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, nsmul_eq_mul,
      Rat.den_mul_eq_num]
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨r.num, by simp⟩

private theorem nontrivial_rat_quotient : Nontrivial (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) := by
  refine ⟨((1 / 2 : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)), 0, fun h => ?_⟩
  rw [QuotientAddGroup.eq_zero_iff] at h
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h
  have h2 : (2 * k : ℚ) = 1 := by
    rw [zsmul_eq_mul, _root_.mul_one] at hk
    rw [hk]
    norm_num
  have h3 : (2 * k : ℤ) = 1 := by exact_mod_cast h2
  omega

/-- Singular cohomology with coefficients in `ℚ/ℤ` is a generalized cohomology theory that
carries no products making it multiplicative: the group `H⁰(pt; ℚ/ℤ) = ℚ/ℤ` is divisible, all
its elements have finite order, and it is not trivial. -/
theorem not_exists_toGeneralizedCohomologyTheory_eq_singular :
    ¬∃ T : MultiplicativeCohomologyTheory.{0}, T.toGeneralizedCohomologyTheory =
      GeneralizedCohomologyTheory.singular ℤ
        (ModuleCat.of ℤ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))) := by
  rintro ⟨T, hT⟩
  have hA : T.A = (GeneralizedCohomologyTheory.singular ℤ
      (ModuleCat.of ℤ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))).A :=
    congrArg GeneralizedCohomologyTheory.A hT
  have e₀ : (T.A 0).obj (op (incl.obj (TopCat.of PUnit))) ≃+
      (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) := by
    rw [hA]
    exact GeneralizedCohomologyTheory.singularPointEquiv ℤ
      (ModuleCat.of ℤ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))
  let e : (T.A 0).obj (op (ofSubset (∅ : Set (TopCat.of PUnit)))) ≃+
      (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :=
    ((T.A 0).mapIso (emptyIso (TopCat.of PUnit)).op).addCommGroupIsoToAddEquiv.symm.trans e₀
  have := T.subsingleton_of_divisible_of_torsion (X := TopCat.of PUnit)
    (fun x n hn => by
      obtain ⟨y, hy⟩ := exists_nsmul_eq_mk (e x) n hn
      exact ⟨e.symm y, e.injective (by rw [map_nsmul, e.apply_symm_apply, hy])⟩)
    (fun x => by
      obtain ⟨n, hn, hx⟩ := exists_nsmul_eq_zero (e x)
      exact ⟨n, hn, e.injective (by rw [map_nsmul, hx, map_zero])⟩) ∅ 0
  have hs := e.symm.toEquiv.subsingleton
  have := nontrivial_rat_quotient
  exact not_subsingleton (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) hs

end MultiplicativeCohomologyTheory

end TopPair

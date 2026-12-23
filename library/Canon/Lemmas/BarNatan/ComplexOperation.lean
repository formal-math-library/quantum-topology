import Canon.BarNatan.ComplexOperation
import Canon.Lemmas.BarNatan.SlotAdditive
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Homology.Homotopy

/-!
# The operation of a multi-slot functor on complexes: functoriality, homotopy, composition

Let `F : (∀ i, C i) ⥤ C'` be a functor on a product of preadditive categories that is additive
in each slot (`BarNatan.IsSlotAdditive`).  This file proves, for the tensor-type complexes
`BarNatan.operationComplex F Ω S` and for the operation `BarNatan.complexOperation F` on formal
complexes:

* `operationD_comp_operationD`, `operationComplex_d`: the prescribed differential squares to
  zero, so it is the differential of the complex;
* `operationMap`, `operationMap_id`, `operationMap_comp`: chain maps in the slots induce a chain
  map, functorially; `complexOperationFunctor` and `complexOperationIso` are the resulting
  functor on formal complexes and its value on isomorphisms;
* `operationHomotopy`, `nonempty_homotopy_operationMap`, `complexOperationMap_homotopic`:
  homotopic chain maps induce homotopic chain maps;
* `nonempty_homotopyEquiv_complexOperation`: homotopy equivalent families of complexes have
  homotopy equivalent images, the second part of Bar-Natan's Theorem 2;
* `complexOperationCongr`: naturally isomorphic functors induce isomorphic operations;
* `complexOperationSigmaIso`: the operation of a composite functor `sigmaComp e F G` is the
  operation of `G` applied to the results of the operations of the functors `F i` (the
  associativity of the operations that planar arc diagrams induce on formal complexes);
* `complexOperationUnitIso`: the operation of the projection of a product with one factor is
  the identity (the operation of a radial arc diagram);
* `complexOperationSlotIso`: relisting the slots of a functor in the same order does not change
  its operation.

The proofs put all chain objects of a complex together (`flatObj`), so that differentials, chain
maps and homotopies become single matrices (`flatD`, `flatMap`, `flatOf`), apply the sign rule
of `Canon.Lemmas.BarNatan.SlotAdditive` to the entrywise extension of `F`, and cut the resulting
matrices into their blocks by total degree (`gradedPiece`).  The isomorphisms of the last three
items match the summands of the two complexes one by one (`complexIsoOfEquiv`).
-/

open CategoryTheory

namespace BarNatan

universe v v' u u'

/-! ### Matrices between the summands of two complexes -/

section Flat

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- The matrix of morphisms between the summands of two complexes of formal direct sums, in the
degrees of two finite sets, that is assembled from a family of morphisms between the chain
objects in all pairs of degrees. -/
def flatOf {K L : CochainComplex (Mat_ A) ℤ} (φ : ∀ p q, K.X p ⟶ L.X q) (S S' : Finset ℤ) :
    flatObj K S ⟶ flatObj L S' :=
  fun x y => φ x.1 y.1 x.2 y.2

/-- The matrix of all differentials is assembled from the family of the differentials. -/
theorem flatD_eq_flatOf (K : CochainComplex (Mat_ A) ℤ) (S : Finset ℤ) :
    flatD K S = flatOf K.d S S :=
  rfl

/-- Composition of assembled matrices, when every composite of the two families passes through
at most one intermediate degree and the intermediate set of degrees contains every degree in
which the middle complex is not zero. -/
theorem flatOf_comp {K L M : CochainComplex (Mat_ A) ℤ} (φ : ∀ p q, K.X p ⟶ L.X q)
    (ψ : ∀ q r, L.X q ⟶ M.X r) (χ : ∀ p r, K.X p ⟶ M.X r) (S S' S'' : Finset ℤ)
    (hS' : ∀ q, q ∉ S' → Limits.IsZero (L.X q))
    (hχ : ∀ p r, ∃ q, φ p q ≫ ψ q r = χ p r ∧
      ∀ q', q' ≠ q → φ p q' ≫ ψ q' r = 0) :
    flatOf φ S S' ≫ flatOf ψ S' S'' = flatOf χ S S'' := by
  classical
  ext x z
  obtain ⟨q, hq, hq'⟩ := hχ x.1 z.1
  have h1 : (flatOf φ S S' ≫ flatOf ψ S' S'') x z =
      ∑ p : S', (φ x.1 p ≫ ψ p z.1 : Mat_.Hom _ _) x.2 z.2 := by
    rw [Mat_.comp_apply]
    exact Fintype.sum_sigma _
  rw [h1]
  change _ = χ x.1 z.1 x.2 z.2
  by_cases hmem : q ∈ S'
  · rw [Finset.sum_eq_single (⟨q, hmem⟩ : S')]
    · rw [hq]
    · intro p _ hp
      rw [hq' p fun h => hp (Subtype.ext h)]
      rfl
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · rw [← hq, (hS' q hmem).eq_of_tgt (φ x.1 q) 0, Limits.zero_comp]
      rfl
    · intro p _
      rw [hq' p fun h => hmem (h ▸ p.2)]
      rfl

/-- The family of morphisms between the chain objects of two complexes in all pairs of degrees
that a chain map gives: its components between equal degrees, and zero otherwise. -/
noncomputable def homFamily {K L : CochainComplex (Mat_ A) ℤ} (f : K ⟶ L) (p q : ℤ) :
    K.X p ⟶ L.X q :=
  if h : p = q then f.f p ≫ (L.XIsoOfEq h).hom else 0

/-- Between equal degrees the family of a chain map is its component. -/
theorem homFamily_self {K L : CochainComplex (Mat_ A) ℤ} (f : K ⟶ L) (p : ℤ) :
    homFamily f p p = f.f p := by
  rw [homFamily, dif_pos rfl, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]

/-- Between different degrees the family of a chain map is zero. -/
theorem homFamily_of_ne {K L : CochainComplex (Mat_ A) ℤ} (f : K ⟶ L) {p q : ℤ}
    (h : p ≠ q) : homFamily f p q = 0 := by
  rw [homFamily, dif_neg h]

/-- The matrix of a chain map between the summands of two complexes of formal direct sums in the
degrees of two finite sets. -/
noncomputable def flatMap {K L : CochainComplex (Mat_ A) ℤ} (f : K ⟶ L) (S S' : Finset ℤ) :
    flatObj K S ⟶ flatObj L S' :=
  flatOf (homFamily f) S S'

/-- The matrix of the identity chain map is the identity. -/
theorem flatMap_id (K : CochainComplex (Mat_ A) ℤ) (S : Finset ℤ) :
    flatMap (𝟙 K) S S = 𝟙 (flatObj K S) := by
  classical
  ext x y
  obtain ⟨p, j⟩ := x
  obtain ⟨q, j'⟩ := y
  change homFamily (𝟙 K) p q j j' = _
  by_cases hpq : p = q
  · subst hpq
    rw [homFamily_self, HomologicalComplex.id_f]
    by_cases hj : j = j'
    · subst hj
      exact (Mat_.id_apply_self (K.X p) j).trans (Mat_.id_apply_self (flatObj K S) ⟨p, j⟩).symm
    · exact (Mat_.id_apply_of_ne (K.X p) j j' hj).trans (Mat_.id_apply_of_ne (flatObj K S)
        ⟨p, j⟩ ⟨p, j'⟩ fun h => hj (by cases h; rfl)).symm
  · rw [homFamily_of_ne _ fun h => hpq (Subtype.ext h), Mat_.id_apply_of_ne _ _ _ fun h =>
      hpq (congrArg Sigma.fst h)]
    rfl

/-- The matrix of a composite of chain maps is the composite of their matrices, when the set of
degrees in the middle contains all degrees in which the middle complex is not zero. -/
theorem flatMap_comp {K L M : CochainComplex (Mat_ A) ℤ} (f : K ⟶ L) (g : L ⟶ M)
    (S S' S'' : Finset ℤ) (hS' : ∀ q, q ∉ S' → Limits.IsZero (L.X q)) :
    flatMap f S S' ≫ flatMap g S' S'' = flatMap (f ≫ g) S S'' := by
  refine flatOf_comp _ _ _ S S' S'' hS' fun p r => ⟨p, ?_, fun q' hq' => ?_⟩
  · rw [homFamily_self]
    by_cases hpr : p = r
    · subst hpr
      rw [homFamily_self, homFamily_self, HomologicalComplex.comp_f]
    · rw [homFamily_of_ne _ hpr, homFamily_of_ne _ hpr, Limits.comp_zero]
  · rw [homFamily_of_ne _ (Ne.symm hq'), Limits.zero_comp]

/-- The matrix of a chain map commutes with the matrices of the differentials. -/
theorem flatMap_comp_flatD {K L : CochainComplex (Mat_ A) ℤ} (f : K ⟶ L) (S S' : Finset ℤ)
    (hS : ∀ q, q ∉ S → Limits.IsZero (K.X q))
    (hS' : ∀ q, q ∉ S' → Limits.IsZero (L.X q)) :
    flatMap f S S' ≫ flatD L S' = flatD K S ≫ flatMap f S S' := by
  have h1 : flatMap f S S' ≫ flatD L S' = flatOf (fun p r => K.d p r ≫ f.f r) S S' := by
    refine flatOf_comp _ _ _ S S' S' hS' fun p r => ⟨p, ?_, fun q' hq' => ?_⟩
    · rw [homFamily_self, f.comm]
    · rw [homFamily_of_ne _ (Ne.symm hq'), Limits.zero_comp]
  have h2 : flatD K S ≫ flatMap f S S' = flatOf (fun p r => K.d p r ≫ f.f r) S S' := by
    refine flatOf_comp _ _ _ S S S' hS fun p r => ⟨r, ?_, fun q' hq' => ?_⟩
    · rw [homFamily_self]
    · rw [homFamily_of_ne _ hq', Limits.comp_zero]
  rw [h1, h2]

/-- A matrix of morphisms between the summands of two complexes is *homogeneous of degree `n`*
when its nonzero entries go from summands of degree `p` to summands of degree `p + n`. -/
def FlatHomogeneous {K L : CochainComplex (Mat_ A) ℤ} {S S' : Finset ℤ}
    (u : flatObj K S ⟶ flatObj L S') (n : ℤ) : Prop :=
  ∀ a b, u a b ≠ 0 → (b.1 : ℤ) = a.1 + n

/-- The matrix of all differentials raises the degree by one. -/
theorem flatHomogeneous_flatD (K : CochainComplex (Mat_ A) ℤ) (S : Finset ℤ) :
    FlatHomogeneous (flatD K S) 1 := by
  intro a b h
  by_contra hne
  apply h
  change K.d a.1 b.1 a.2 b.2 = 0
  rw [K.shape _ _ fun h' => hne h'.symm]
  rfl

/-- The matrix of a chain map preserves the degree. -/
theorem flatHomogeneous_flatMap {K L : CochainComplex (Mat_ A) ℤ} (f : K ⟶ L)
    (S S' : Finset ℤ) : FlatHomogeneous (flatMap f S S') 0 := by
  intro a b h
  by_contra hne
  apply h
  change homFamily f a.1 b.1 a.2 b.2 = 0
  rw [homFamily_of_ne _ fun h' => hne (by rw [← h', add_zero])]
  rfl

/-- The matrix of a homotopy lowers the degree by one. -/
theorem flatHomogeneous_homotopy {K L : CochainComplex (Mat_ A) ℤ} {f g : K ⟶ L}
    (h : Homotopy f g) (S S' : Finset ℤ) : FlatHomogeneous (flatOf h.hom S S') (-1) := by
  intro a b hab
  by_contra hne
  apply hab
  change h.hom a.1 b.1 a.2 b.2 = 0
  rw [h.zero _ _ fun h' : (b.1 : ℤ) + 1 = a.1 => hne (by omega)]
  rfl

/-- The identity matrix preserves the degree. -/
theorem flatHomogeneous_id (K : CochainComplex (Mat_ A) ℤ) (S : Finset ℤ) :
    FlatHomogeneous (𝟙 (flatObj K S)) 0 := by
  intro a b h
  by_contra hne
  apply h
  exact Mat_.id_apply_of_ne _ a b fun h' => hne (by rw [h', add_zero])

/-- The diagonal matrix of signs on the summands of a complex of formal direct sums: `(-1)^p`
on the summands of degree `p`. -/
noncomputable def flatSign (K : CochainComplex (Mat_ A) ℤ) (S : Finset ℤ) :
    flatObj K S ⟶ flatObj K S :=
  signHom (flatObj K S) fun a => (-1) ^ (a.1 : ℤ).natAbs

/-- The sign `(-1)^|n|` is the value of Mathlib's `Int.negOnePow` at `n`. -/
theorem neg_one_pow_natAbs (n : ℤ) : (-1 : ℤ) ^ n.natAbs = (n.negOnePow : ℤ) := by
  have h := Int.coe_negOnePow ℤ n
  rw [Int.cast_id] at h
  exact h.symm

/-- The matrix of the signs `(-1)^p` preserves the degree. -/
theorem flatHomogeneous_flatSign (K : CochainComplex (Mat_ A) ℤ) (S : Finset ℤ) :
    FlatHomogeneous (flatSign K S) 0 := by
  intro a b h
  by_contra hne
  apply h
  change _ • (𝟙 (flatObj K S) : Mat_.Hom _ _) a b = 0
  rw [Mat_.id_apply_of_ne _ a b fun h' => hne (by rw [h', add_zero]), smul_zero]

/-- The matrix of the signs `(-1)^p` is an involution. -/
theorem flatSign_comp_flatSign (K : CochainComplex (Mat_ A) ℤ) (S : Finset ℤ) :
    flatSign K S ≫ flatSign K S = 𝟙 (flatObj K S) := by
  ext a b
  rw [flatSign, signHom_comp_apply]
  change ((-1 : ℤ) ^ (a.1 : ℤ).natAbs) • (((-1 : ℤ) ^ (a.1 : ℤ).natAbs) •
    (𝟙 (flatObj K S) : Mat_.Hom _ _) a b) = _
  rw [smul_smul, ← pow_add, Even.neg_one_pow (Even.add_self _), one_smul]

/-- A matrix that is homogeneous of degree `0` commutes with the signs. -/
theorem flatSign_comm {K L : CochainComplex (Mat_ A) ℤ} {S S' : Finset ℤ}
    (u : flatObj K S ⟶ flatObj L S') (hu : FlatHomogeneous u 0) :
    u ≫ flatSign L S' = flatSign K S ≫ u := by
  ext a b
  rw [flatSign, flatSign, signHom_comp_apply, comp_signHom_apply]
  by_cases h : u a b = 0
  · rw [h, smul_zero, smul_zero]
  · rw [hu a b h, add_zero]

/-- A matrix that is homogeneous of degree `1` or `-1` anticommutes with the signs. -/
theorem flatSign_anticomm {K L : CochainComplex (Mat_ A) ℤ} {S S' : Finset ℤ}
    (u : flatObj K S ⟶ flatObj L S') (n : ℤ) (hn : n = 1 ∨ n = -1)
    (hu : FlatHomogeneous u n) :
    flatSign K S ≫ u = -(u ≫ flatSign L S') := by
  ext a b
  rw [mat_neg_apply, flatSign, flatSign, signHom_comp_apply, comp_signHom_apply]
  by_cases h : u a b = 0
  · rw [h, smul_zero, smul_zero, neg_zero]
  · rw [hu a b h, neg_one_pow_natAbs, neg_one_pow_natAbs, Int.negOnePow_add]
    have hn' : (n.negOnePow : ℤ) = -1 := by
      rcases hn with rfl | rfl
      · rfl
      · rfl
    rw [Units.val_mul, hn', mul_neg_one, neg_smul, neg_neg]

/-- A chain homotopy between two chain maps, as an identity between the matrices of the chain
maps, of the homotopy and of the differentials. -/
theorem flatMap_sub_flatMap {K L : CochainComplex (Mat_ A) ℤ} {f g : K ⟶ L} (h : Homotopy f g)
    (S S' : Finset ℤ) (hS : ∀ q, q ∉ S → Limits.IsZero (K.X q))
    (hS' : ∀ q, q ∉ S' → Limits.IsZero (L.X q)) :
    flatMap f S S' - flatMap g S S' =
      flatD K S ≫ flatOf h.hom S S' + flatOf h.hom S S' ≫ flatD L S' := by
  have h1 : flatD K S ≫ flatOf h.hom S S' =
      flatOf (fun p r => K.d p (r + 1) ≫ h.hom (r + 1) r) S S' := by
    refine flatOf_comp _ _ _ S S S' hS fun p r => ⟨r + 1, rfl, fun q' hq' => ?_⟩
    rw [h.zero _ _ fun h' : r + 1 = q' => hq' h'.symm, Limits.comp_zero]
  have h2 : flatOf h.hom S S' ≫ flatD L S' =
      flatOf (fun p r => h.hom p (p - 1) ≫ L.d (p - 1) r) S S' := by
    refine flatOf_comp _ _ _ S S' S' hS' fun p r => ⟨p - 1, rfl, fun q' hq' => ?_⟩
    rw [h.zero _ _ fun h' : q' + 1 = p => hq' (by omega), Limits.zero_comp]
  rw [h1, h2]
  ext x y
  obtain ⟨p, j⟩ := x
  obtain ⟨r, j'⟩ := y
  change homFamily f p r j j' - homFamily g p r j j' =
    (K.d p (r + 1) ≫ h.hom (r + 1) r : Mat_.Hom _ _) j j' +
      (h.hom p (p - 1) ≫ L.d (p - 1) r : Mat_.Hom _ _) j j'
  by_cases hpr : (p : ℤ) = r
  · obtain ⟨p, hp⟩ := p
    obtain ⟨r, hr⟩ := r
    obtain rfl : p = r := hpr
    rw [homFamily_self, homFamily_self]
    have hc := h.comm p
    rw [dNext_eq h.hom (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl),
      prevD_eq h.hom (show (ComplexShape.up ℤ).Rel (p - 1) p from by simp)] at hc
    rw [hc]
    change _ + _ + g.f p j j' - g.f p j j' = _
    rw [add_sub_cancel_right]
  · rw [homFamily_of_ne _ hpr, homFamily_of_ne _ hpr,
      K.shape _ _ fun h' : (p : ℤ) + 1 = r + 1 => hpr (by omega), Limits.zero_comp,
      L.shape _ _ fun h' : (p : ℤ) - 1 + 1 = r => hpr (by omega), Limits.comp_zero]
    change (0 : _ ⟶ _) - 0 = 0 + 0
    rw [sub_zero, add_zero]

end Flat

/-! ### All summands at once -/

section Total

variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
variable {C' : Type u'} [Category.{v'} C'] [Preadditive C']

/-- The sign of a slot is the product of the signs `(-1)^(r l)` of the slots before it. -/
theorem operationSign_eq_prod (r : ι → ℤ) (i : ι) :
    operationSign r i = ∏ l ∈ Finset.univ.filter (· < i), (-1 : ℤ) ^ (r l).natAbs := by
  unfold operationSign
  have h : ∀ J : Finset ι,
      (-1 : ℤ) ^ (∑ l ∈ J, r l).natAbs = ∏ l ∈ J, (-1 : ℤ) ^ (r l).natAbs := by
    intro J
    induction J using Finset.induction_on with
    | empty => simp
    | insert a J ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, neg_one_pow_natAbs, Int.negOnePow_add,
        Units.val_mul, ← neg_one_pow_natAbs, ← neg_one_pow_natAbs, ih]
  exact h _

/-- The matrix of all differentials of a complex of formal direct sums has square zero. -/
theorem flatD_comp_flatD {A : Type u} [Category.{v} A] [Preadditive A]
    (K : CochainComplex (Mat_ A) ℤ) (S : Finset ℤ) : flatD K S ≫ flatD K S = 0 := by
  ext x z
  change ∑ y : (Σ p : S, (K.X p).ι), K.d x.1 y.1 x.2 y.2 ≫ K.d y.1 z.1 y.2 z.2 = 0
  rw [Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun p _ => ?_
  exact congrFun (congrFun (K.d_comp_d x.1 p z.1) x.2) z.2

/-- The total degree of a choice of one summand from every complex of a family. -/
def totalDegree {Ω : ∀ i, CochainComplex (Mat_ (C i)) ℤ} {S : ι → Finset ℤ}
    (x : ∀ i, (flatObj (Ω i) (S i)).ι) : ℤ :=
  ∑ i, ((x i).1 : ℤ)

/-- The differential that a functor on a product category induces on the formal direct sum of its
values at all choices of one summand from every complex of a family, without the grading: the
sum over the slots `i` of the entrywise extension of the functor at the family "signs before
`i`, differentials at `i`, identities after `i`". -/
noncomputable def totalD (F : (∀ i, C i) ⥤ C') (Ω : ∀ i, CochainComplex (Mat_ (C i)) ℤ)
    (S : ι → Finset ℤ) :
    matObj F (fun i => flatObj (Ω i) (S i)) ⟶ matObj F (fun i => flatObj (Ω i) (S i)) :=
  ∑ i, matMap F (koszulFamily (fun l => flatSign (Ω l) (S l)) (fun l => flatD (Ω l) (S l))
    (fun l => 𝟙 (flatObj (Ω l) (S l))) i)

variable {F : (∀ i, C i) ⥤ C'}

/-- The entries of the ungraded differential are the prescribed entries `operationEntry`. -/
theorem totalD_apply (hF : IsSlotAdditive F) (Ω : ∀ i, CochainComplex (Mat_ (C i)) ℤ)
    (S : ι → Finset ℤ) (x y : ∀ i, (flatObj (Ω i) (S i)).ι) :
    totalD F Ω S x y = operationEntry F Ω S x y := by
  unfold totalD operationEntry
  refine (mat_sum_apply (M := matObj F fun i => flatObj (Ω i) (S i))
    (N := matObj F fun i => flatObj (Ω i) (S i)) Finset.univ
    (fun i => matMap F (koszulFamily (fun l => flatSign (Ω l) (S l))
      (fun l => flatD (Ω l) (S l)) (fun l => 𝟙 (flatObj (Ω l) (S l))) i)) x y).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [operationSign_eq_prod]
  exact matMap_koszulFamily_apply hF (fun l => flatObj (Ω l) (S l))
    (fun l a => (-1 : ℤ) ^ ((a.1 : ℤ)).natAbs) (fun l => flatD (Ω l) (S l)) i x y

/-- The ungraded differential has square zero. -/
theorem totalD_comp_totalD (hF : IsSlotAdditive F) (Ω : ∀ i, CochainComplex (Mat_ (C i)) ℤ)
    (S : ι → Finset ℤ) : totalD F Ω S ≫ totalD F Ω S = 0 :=
  koszul_comp_self (isSlotAdditive_matFunctor hF) (fun l => flatObj (Ω l) (S l))
    (fun l => flatD (Ω l) (S l)) (fun l => flatSign (Ω l) (S l))
    (fun l => flatD_comp_flatD (Ω l) (S l))
    (fun l => flatSign_anticomm _ 1 (.inl rfl) (flatHomogeneous_flatD (Ω l) (S l)))

/-- A matrix of morphisms between the formal direct sums of the values of `F` at all choices of
summands of two families of complexes is *homogeneous of degree `n`* when its nonzero entries
raise the total degree by `n`. -/
def TotalHomogeneous {Ω Ω' : ∀ i, CochainComplex (Mat_ (C i)) ℤ} {S S' : ι → Finset ℤ}
    (a : matObj F (fun i => flatObj (Ω i) (S i)) ⟶ matObj F (fun i => flatObj (Ω' i) (S' i)))
    (n : ℤ) : Prop :=
  ∀ x y, a x y ≠ 0 → totalDegree y = totalDegree x + n

/-- The entrywise extension of `F` at a family of homogeneous matrices is homogeneous of the sum
of their degrees. -/
theorem totalHomogeneous_matMap (hF : IsSlotAdditive F)
    {Ω Ω' : ∀ i, CochainComplex (Mat_ (C i)) ℤ} {S S' : ι → Finset ℤ}
    (u : ∀ i, flatObj (Ω i) (S i) ⟶ flatObj (Ω' i) (S' i)) (n : ι → ℤ)
    (hu : ∀ i, FlatHomogeneous (u i) (n i)) : TotalHomogeneous (matMap F u) (∑ i, n i) := by
  intro x y h
  unfold totalDegree
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => hu i (x i) (y i) fun h0 => h ?_
  exact hF.map_eq_zero _ i h0

/-- A sum of matrices that are homogeneous of the same degree is homogeneous of that degree. -/
theorem TotalHomogeneous.sum {Ω Ω' : ∀ i, CochainComplex (Mat_ (C i)) ℤ}
    {S S' : ι → Finset ℤ} {α : Type*} (t : Finset α)
    (a : α → (matObj F (fun i => flatObj (Ω i) (S i)) ⟶
      matObj F (fun i => flatObj (Ω' i) (S' i)))) (n : ℤ)
    (ha : ∀ k ∈ t, TotalHomogeneous (a k) n) : TotalHomogeneous (∑ k ∈ t, a k) n := by
  intro x y h
  rw [mat_sum_apply] at h
  obtain ⟨k, hk, hk0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ha k hk x y hk0

/-- The ungraded differential raises the total degree by one. -/
theorem totalHomogeneous_totalD (hF : IsSlotAdditive F)
    (Ω : ∀ i, CochainComplex (Mat_ (C i)) ℤ) (S : ι → Finset ℤ) :
    TotalHomogeneous (totalD F Ω S) 1 := by
  refine TotalHomogeneous.sum _ _ 1 fun i _ => ?_
  have h := totalHomogeneous_matMap hF (koszulFamily (fun l => flatSign (Ω l) (S l))
    (fun l => flatD (Ω l) (S l)) (fun l => 𝟙 (flatObj (Ω l) (S l))) i)
    (fun l => if l = i then 1 else 0) (fun l => by
      rcases lt_trichotomy l i with h | h | h
      · rw [koszulFamily_of_lt _ _ _ h, if_neg (ne_of_lt h)]
        exact flatHomogeneous_flatSign _ _
      · subst h
        rw [koszulFamily_self, if_pos rfl]
        exact flatHomogeneous_flatD _ _
      · rw [koszulFamily_of_gt _ _ _ h, if_neg (ne_of_gt h)]
        exact flatHomogeneous_id _ _)
  rw [Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)] at h
  exact h

end Total

/-! ### The graded pieces -/

section Graded

variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
variable {C' : Type u'} [Category.{v'} C'] [Preadditive C']
variable {F : (∀ i, C i) ⥤ C'}

/-- The block of a matrix of morphisms between all summands that goes from the summands of
total degree `r` to the summands of total degree `r'`, as a morphism between the chain objects
of the tensor-type complexes. -/
def gradedPiece {Ω Ω' : ∀ i, CochainComplex (Mat_ (C i)) ℤ} {S S' : ι → Finset ℤ}
    (a : matObj F (fun i => flatObj (Ω i) (S i)) ⟶ matObj F (fun i => flatObj (Ω' i) (S' i)))
    (r r' : ℤ) : (operationComplex F Ω S).X r ⟶ (operationComplex F Ω' S').X r' :=
  fun (x : (operationObj F Ω S r).ι) (y : (operationObj F Ω' S' r').ι) => a x.1 y.1

/-- The composite of two blocks, the first one taken from a homogeneous matrix, is the block of
the composite matrix. -/
theorem gradedPiece_comp {Ω Ω' Ω'' : ∀ i, CochainComplex (Mat_ (C i)) ℤ}
    {S S' S'' : ι → Finset ℤ}
    (a : matObj F (fun i => flatObj (Ω i) (S i)) ⟶ matObj F (fun i => flatObj (Ω' i) (S' i)))
    (b : matObj F (fun i => flatObj (Ω' i) (S' i)) ⟶
      matObj F (fun i => flatObj (Ω'' i) (S'' i)))
    (n : ℤ) (ha : TotalHomogeneous a n) (r q r'' : ℤ) (hq : q = r + n) :
    gradedPiece a r q ≫ gradedPiece b q r'' = gradedPiece (a ≫ b) r r'' := by
  classical
  funext (x : (operationObj F Ω S r).ι) (z : (operationObj F Ω'' S'' r'').ι)
  change ∑ y : (operationObj F Ω' S' q).ι, a x.1 y.1 ≫ b y.1 z.1 =
    ∑ y : (∀ i, (flatObj (Ω' i) (S' i)).ι), a x.1 y ≫ b y z.1
  rw [← Finset.sum_subtype (Finset.univ.filter fun y : ∀ i, (flatObj (Ω' i) (S' i)).ι =>
    ∑ i, ((y i).1 : ℤ) = q) (fun y => by simp) (fun y => a x.1 y ≫ b y z.1)]
  rw [Finset.sum_filter_of_ne]
  intro y _ hy
  have h1 : a x.1 y ≠ 0 := fun h0 => hy (by rw [h0, Limits.zero_comp])
  have h2 := ha x.1 y h1
  unfold totalDegree at h2
  rw [h2, x.2, hq]

/-- The block of a sum of matrices is the sum of the blocks. -/
theorem gradedPiece_add {Ω Ω' : ∀ i, CochainComplex (Mat_ (C i)) ℤ} {S S' : ι → Finset ℤ}
    (a b : matObj F (fun i => flatObj (Ω i) (S i)) ⟶ matObj F (fun i => flatObj (Ω' i) (S' i)))
    (r r' : ℤ) : gradedPiece (a + b) r r' = gradedPiece a r r' + gradedPiece b r r' :=
  rfl

/-- The block of a difference of matrices is the difference of the blocks. -/
theorem gradedPiece_sub {Ω Ω' : ∀ i, CochainComplex (Mat_ (C i)) ℤ} {S S' : ι → Finset ℤ}
    (a b : matObj F (fun i => flatObj (Ω i) (S i)) ⟶ matObj F (fun i => flatObj (Ω' i) (S' i)))
    (r r' : ℤ) : gradedPiece (a - b) r r' = gradedPiece a r r' - gradedPiece b r r' :=
  rfl

/-- The diagonal blocks of the identity matrix are identities. -/
theorem gradedPiece_id (Ω : ∀ i, CochainComplex (Mat_ (C i)) ℤ) (S : ι → Finset ℤ)
    (r : ℤ) :
    gradedPiece (𝟙 (matObj F fun i => flatObj (Ω i) (S i))) r r =
      𝟙 ((operationComplex F Ω S).X r) := by
  funext (x : (operationObj F Ω S r).ι) (y : (operationObj F Ω S r).ι)
  by_cases h : x = y
  · subst h
    exact (Mat_.id_apply_self (matObj F fun i => flatObj (Ω i) (S i)) x.1).trans
      (Mat_.id_apply_self (operationObj F Ω S r) x).symm
  · exact (Mat_.id_apply_of_ne (matObj F fun i => flatObj (Ω i) (S i)) x.1 y.1
      fun h' => h (Subtype.ext h')).trans (Mat_.id_apply_of_ne (operationObj F Ω S r) x y h).symm

/-- A homogeneous matrix has no block between degrees that do not differ by its degree. -/
theorem gradedPiece_eq_zero {Ω Ω' : ∀ i, CochainComplex (Mat_ (C i)) ℤ}
    {S S' : ι → Finset ℤ}
    (a : matObj F (fun i => flatObj (Ω i) (S i)) ⟶ matObj F (fun i => flatObj (Ω' i) (S' i)))
    (n : ℤ) (ha : TotalHomogeneous a n) (r r' : ℤ) (h : r' ≠ r + n) :
    gradedPiece a r r' = 0 := by
  funext (x : (operationObj F Ω S r).ι) (y : (operationObj F Ω' S' r').ι)
  by_contra h0
  apply h
  have h2 := ha x.1 y.1 h0
  unfold totalDegree at h2
  rw [← y.2, ← x.2, h2]

/-- For a functor additive in each slot, the prescribed differential is a block of the ungraded
differential. -/
theorem operationD_eq_gradedPiece (hF : IsSlotAdditive F)
    (Ω : ∀ i, CochainComplex (Mat_ (C i)) ℤ) (S : ι → Finset ℤ) (r : ℤ) :
    operationD F Ω S r = gradedPiece (totalD F Ω S) r (r + 1) := by
  funext x y
  exact (totalD_apply hF Ω S x.1 y.1).symm

/-- **The prescribed differential squares to zero** for a functor additive in each slot. -/
theorem operationD_comp_operationD (hF : IsSlotAdditive F)
    (Ω : ∀ i, CochainComplex (Mat_ (C i)) ℤ) (S : ι → Finset ℤ) (r : ℤ) :
    operationD F Ω S r ≫ operationD F Ω S (r + 1) = 0 := by
  have h := gradedPiece_comp _ (totalD F Ω S) 1 (totalHomogeneous_totalD hF Ω S) r (r + 1)
    (r + 1 + 1) rfl
  rw [totalD_comp_totalD hF] at h
  rw [operationD_eq_gradedPiece hF, operationD_eq_gradedPiece hF]
  exact h

/-- For a functor additive in each slot, the differentials of the tensor-type complex are the
blocks of the ungraded differential. -/
theorem operationComplex_d (hF : IsSlotAdditive F) (Ω : ∀ i, CochainComplex (Mat_ (C i)) ℤ)
    (S : ι → Finset ℤ) (r r' : ℤ) (h : r + 1 = r') :
    (operationComplex F Ω S).d r r' = gradedPiece (totalD F Ω S) r r' := by
  subst h
  have key : ∀ (d : ∀ n, operationObj F Ω S n ⟶ operationObj F Ω S (n + 1))
      (sq : ∀ n, d n ≫ d (n + 1) = 0),
      (CochainComplex.of (operationObj F Ω S) d sq).d r (r + 1) = d r :=
    fun d _ => CochainComplex.of_d (operationObj F Ω S) d r
  unfold operationComplex
  rw [key]
  exact (if_pos fun n => operationD_comp_operationD hF Ω S n).trans
    (operationD_eq_gradedPiece hF Ω S r)

end Graded

/-! ### Chain maps and homotopies -/

section Maps

variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
variable {C' : Type u'} [Category.{v'} C'] [Preadditive C']
variable {F : (∀ i, C i) ⥤ C'}

/-- The entrywise extension of `F` at the matrices of a family of chain maps preserves the total
degree. -/
theorem totalHomogeneous_matMap_flatMap (hF : IsSlotAdditive F)
    {Ω Ω' : ∀ i, CochainComplex (Mat_ (C i)) ℤ} (f : ∀ i, Ω i ⟶ Ω' i)
    (S S' : ι → Finset ℤ) :
    TotalHomogeneous (matMap F fun i => flatMap (f i) (S i) (S' i)) 0 := by
  have h := totalHomogeneous_matMap hF (fun i => flatMap (f i) (S i) (S' i)) (fun _ => 0)
    (fun i => flatHomogeneous_flatMap _ _ _)
  rwa [Finset.sum_const_zero] at h

/-- The entrywise extension of `F` at the matrices of a family of chain maps commutes with the
ungraded differentials. -/
theorem matMap_flatMap_comp_totalD (hF : IsSlotAdditive F)
    {Ω Ω' : ∀ i, CochainComplex (Mat_ (C i)) ℤ} (f : ∀ i, Ω i ⟶ Ω' i)
    (S S' : ι → Finset ℤ)
    (hS : ∀ i q, q ∉ S i → Limits.IsZero ((Ω i).X q))
    (hS' : ∀ i q, q ∉ S' i → Limits.IsZero ((Ω' i).X q)) :
    (matMap F fun i => flatMap (f i) (S i) (S' i)) ≫ totalD F Ω' S' =
      totalD F Ω S ≫ matMap F fun i => flatMap (f i) (S i) (S' i) :=
  koszul_comm (G := matFunctor F hF) (fun l => flatD (Ω l) (S l)) (fun l => flatSign (Ω l) (S l))
    (fun l => flatD (Ω' l) (S' l)) (fun l => flatSign (Ω' l) (S' l))
    (fun l => flatMap (f l) (S l) (S' l))
    (fun l => flatMap_comp_flatD (f l) (S l) (S' l) (hS l) (hS' l))
    (fun _ => flatSign_comm _ (flatHomogeneous_flatMap _ _ _))

/-- **The chain map induced by a family of chain maps.**  For a functor `F` additive in each
slot, chain maps `f i : Ω i ⟶ Ω' i` induce a chain map between the tensor-type complexes: its
entry between two choices of summands is `F.map` of the family of the entries of the `f i`.
The sets of degrees have to contain all degrees in which the complexes are not zero. -/
noncomputable def operationMap (hF : IsSlotAdditive F)
    {Ω Ω' : ∀ i, CochainComplex (Mat_ (C i)) ℤ} (f : ∀ i, Ω i ⟶ Ω' i)
    (S S' : ι → Finset ℤ)
    (hS : ∀ i q, q ∉ S i → Limits.IsZero ((Ω i).X q))
    (hS' : ∀ i q, q ∉ S' i → Limits.IsZero ((Ω' i).X q)) :
    operationComplex F Ω S ⟶ operationComplex F Ω' S' where
  f r := gradedPiece (matMap F fun i => flatMap (f i) (S i) (S' i)) r r
  comm' r r' h := by
    rw [operationComplex_d hF Ω S r r' h, operationComplex_d hF Ω' S' r r' h,
      gradedPiece_comp _ _ 0 (totalHomogeneous_matMap_flatMap hF f S S') r r r'
        (add_zero r).symm,
      gradedPiece_comp _ _ 1 (totalHomogeneous_totalD hF Ω S) r r' r' (Eq.symm h),
      matMap_flatMap_comp_totalD hF f S S' hS hS']

/-- The components of the induced chain map are the diagonal blocks of the entrywise extension
of the functor at the matrices of the chain maps. -/
theorem operationMap_f (hF : IsSlotAdditive F)
    {Ω Ω' : ∀ i, CochainComplex (Mat_ (C i)) ℤ} (f : ∀ i, Ω i ⟶ Ω' i)
    (S S' : ι → Finset ℤ)
    (hS : ∀ i q, q ∉ S i → Limits.IsZero ((Ω i).X q))
    (hS' : ∀ i q, q ∉ S' i → Limits.IsZero ((Ω' i).X q)) (r : ℤ) :
    (operationMap hF f S S' hS hS').f r =
      gradedPiece (matMap F fun i => flatMap (f i) (S i) (S' i)) r r :=
  rfl

/-- The chain map induced by identities is the identity. -/
theorem operationMap_id (hF : IsSlotAdditive F) (Ω : ∀ i, CochainComplex (Mat_ (C i)) ℤ)
    (S : ι → Finset ℤ) (hS : ∀ i q, q ∉ S i → Limits.IsZero ((Ω i).X q)) :
    operationMap hF (fun i => 𝟙 (Ω i)) S S hS hS = 𝟙 (operationComplex F Ω S) := by
  refine HomologicalComplex.hom_ext _ _ fun r => ?_
  have h1 : (matMap F fun i => flatMap (𝟙 (Ω i)) (S i) (S i)) =
      𝟙 (matObj F fun i => flatObj (Ω i) (S i)) := by
    rw [← matMap_id hF]
    exact congrArg (matMap F) (funext fun i => flatMap_id (Ω i) (S i))
  exact (congrArg (fun a => gradedPiece a r r) h1).trans (gradedPiece_id Ω S r)

/-- The chain map induced by composites is the composite of the induced chain maps. -/
theorem operationMap_comp (hF : IsSlotAdditive F)
    {Ω Ω' Ω'' : ∀ i, CochainComplex (Mat_ (C i)) ℤ} (f : ∀ i, Ω i ⟶ Ω' i)
    (g : ∀ i, Ω' i ⟶ Ω'' i) (S S' S'' : ι → Finset ℤ)
    (hS : ∀ i q, q ∉ S i → Limits.IsZero ((Ω i).X q))
    (hS' : ∀ i q, q ∉ S' i → Limits.IsZero ((Ω' i).X q))
    (hS'' : ∀ i q, q ∉ S'' i → Limits.IsZero ((Ω'' i).X q)) :
    operationMap hF f S S' hS hS' ≫ operationMap hF g S' S'' hS' hS'' =
      operationMap hF (fun i => f i ≫ g i) S S'' hS hS'' := by
  refine HomologicalComplex.hom_ext _ _ fun r => ?_
  have h1 : (matMap F fun i => flatMap (f i ≫ g i) (S i) (S'' i)) =
      (matMap F fun i => flatMap (f i) (S i) (S' i)) ≫
        matMap F fun i => flatMap (g i) (S' i) (S'' i) := by
    rw [← matMap_comp hF]
    exact congrArg (matMap F) (funext fun i =>
      (flatMap_comp (f i) (g i) (S i) (S' i) (S'' i) (hS' i)).symm)
  exact (gradedPiece_comp _ _ 0 (totalHomogeneous_matMap_flatMap hF f S S') r r r
    (add_zero r).symm).trans (congrArg (fun a => gradedPiece a r r) h1.symm)

/-- The tensor-type complex does not depend, up to isomorphism, on the sets of degrees, as long
as they contain all degrees in which the complexes are not zero. -/
noncomputable def operationComplexIso (hF : IsSlotAdditive F)
    (Ω : ∀ i, CochainComplex (Mat_ (C i)) ℤ) (S S' : ι → Finset ℤ)
    (hS : ∀ i q, q ∉ S i → Limits.IsZero ((Ω i).X q))
    (hS' : ∀ i q, q ∉ S' i → Limits.IsZero ((Ω i).X q)) :
    operationComplex F Ω S ≅ operationComplex F Ω S' where
  hom := operationMap hF (fun i => 𝟙 (Ω i)) S S' hS hS'
  inv := operationMap hF (fun i => 𝟙 (Ω i)) S' S hS' hS
  hom_inv_id := by
    rw [operationMap_comp, ← operationMap_id hF Ω S hS]
    exact congrArg (fun f => operationMap hF f S S hS hS) (funext fun i => Category.comp_id _)
  inv_hom_id := by
    rw [operationMap_comp, ← operationMap_id hF Ω S' hS']
    exact congrArg (fun f => operationMap hF f S' S' hS' hS') (funext fun i => Category.comp_id _)

/-- The matrix, between all summands, of the homotopy that a chain homotopy in the slot `k`
induces: the entrywise extension of `F` at the family "signs times the chain maps before `k`,
the homotopy at `k`, the chain maps after `k`". -/
noncomputable def totalHomotopy (F : (∀ i, C i) ⥤ C')
    {Ω Ω' : ∀ i, CochainComplex (Mat_ (C i)) ℤ} (f : ∀ i, Ω i ⟶ Ω' i)
    (S S' : ι → Finset ℤ)
    (k : ι) {g : Ω k ⟶ Ω' k} (h : Homotopy (f k) g) :
    matObj F (fun i => flatObj (Ω i) (S i)) ⟶ matObj F (fun i => flatObj (Ω' i) (S' i)) :=
  matMap F (koszulFamily (fun l => flatSign (Ω l) (S l) ≫ flatMap (f l) (S l) (S' l))
    (Function.update (fun l => flatMap (f l) (S l) (S' l)) k (flatOf h.hom (S k) (S' k)))
    (fun l => flatMap (f l) (S l) (S' l)) k)

/-- The induced homotopy lowers the total degree by one. -/
theorem totalHomogeneous_totalHomotopy (hF : IsSlotAdditive F)
    {Ω Ω' : ∀ i, CochainComplex (Mat_ (C i)) ℤ} (f : ∀ i, Ω i ⟶ Ω' i)
    (S S' : ι → Finset ℤ)
    (k : ι) {g : Ω k ⟶ Ω' k} (h : Homotopy (f k) g) :
    TotalHomogeneous (totalHomotopy F f S S' k h) (-1) := by
  have h1 := totalHomogeneous_matMap hF
    (koszulFamily (fun l => flatSign (Ω l) (S l) ≫ flatMap (f l) (S l) (S' l))
      (Function.update (fun l => flatMap (f l) (S l) (S' l)) k (flatOf h.hom (S k) (S' k)))
      (fun l => flatMap (f l) (S l) (S' l)) k)
    (fun l => if l = k then -1 else 0) (fun l => by
      rcases lt_trichotomy l k with hl | hl | hl
      · rw [koszulFamily_of_lt _ _ _ hl, if_neg (ne_of_lt hl)]
        intro a b hab
        refine flatHomogeneous_flatMap (f l) (S l) (S' l) a b fun h0 => hab ?_
        rw [flatSign, signHom_comp_apply, h0, smul_zero]
      · subst hl
        rw [koszulFamily_self, if_pos rfl, Function.update_self]
        exact flatHomogeneous_homotopy h _ _
      · rw [koszulFamily_of_gt _ _ _ hl, if_neg (ne_of_gt hl)]
        exact flatHomogeneous_flatMap _ _ _)
  rw [Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ k)] at h1
  exact h1

/-- The induced homotopy satisfies the homotopy identity between all summands. -/
theorem totalD_comp_totalHomotopy (hF : IsSlotAdditive F)
    {Ω Ω' : ∀ i, CochainComplex (Mat_ (C i)) ℤ} (f : ∀ i, Ω i ⟶ Ω' i)
    (S S' : ι → Finset ℤ)
    (hS : ∀ i q, q ∉ S i → Limits.IsZero ((Ω i).X q))
    (hS' : ∀ i q, q ∉ S' i → Limits.IsZero ((Ω' i).X q))
    (k : ι) {g : Ω k ⟶ Ω' k} (h : Homotopy (f k) g) :
    totalD F Ω S ≫ totalHomotopy F f S S' k h + totalHomotopy F f S S' k h ≫ totalD F Ω' S' =
      (matMap F fun i => flatMap (f i) (S i) (S' i)) -
        matMap F fun i => flatMap (Function.update f k g i) (S i) (S' i) := by
  have hupd : (fun i => flatMap (Function.update f k g i) (S i) (S' i)) =
      Function.update (fun l => flatMap (f l) (S l) (S' l)) k (flatMap g (S k) (S' k)) :=
    funext fun i => Function.apply_update (fun l (φ : Ω l ⟶ Ω' l) => flatMap φ (S l) (S' l))
      f k g i
  rw [hupd]
  exact koszul_homotopy (G := matFunctor F hF) (isSlotAdditive_matFunctor hF)
    (fun l => flatD (Ω l) (S l)) (fun l => flatSign (Ω l) (S l))
    (fun l => flatD (Ω' l) (S' l)) (fun l => flatSign (Ω' l) (S' l))
    (fun l => flatMap (f l) (S l) (S' l))
    (fun l => flatMap_comp_flatD (f l) (S l) (S' l) (hS l) (hS' l))
    (fun _ => flatSign_comm _ (flatHomogeneous_flatMap _ _ _))
    (fun l => flatSign_comp_flatSign (Ω l) (S l))
    (fun l => flatSign_anticomm _ 1 (.inl rfl) (flatHomogeneous_flatD (Ω l) (S l)))
    k (flatMap g (S k) (S' k)) (flatOf h.hom (S k) (S' k))
    (flatMap_sub_flatMap h (S k) (S' k) (hS k) (hS' k))
    (flatSign_anticomm _ (-1) (.inr rfl) (flatHomogeneous_homotopy h (S k) (S' k)))

/-- **Homotopies in one slot.**  For a functor additive in each slot, replacing the chain map in
one slot by a homotopic one changes the induced chain map by a homotopy. -/
noncomputable def operationHomotopy (hF : IsSlotAdditive F)
    {Ω Ω' : ∀ i, CochainComplex (Mat_ (C i)) ℤ} (f : ∀ i, Ω i ⟶ Ω' i)
    (S S' : ι → Finset ℤ)
    (hS : ∀ i q, q ∉ S i → Limits.IsZero ((Ω i).X q))
    (hS' : ∀ i q, q ∉ S' i → Limits.IsZero ((Ω' i).X q))
    (k : ι) {g : Ω k ⟶ Ω' k} (h : Homotopy (f k) g) :
    Homotopy (operationMap hF f S S' hS hS')
      (operationMap hF (Function.update f k g) S S' hS hS') where
  hom r r' := gradedPiece (totalHomotopy F f S S' k h) r r'
  zero r r' hrr' := gradedPiece_eq_zero _ (-1) (totalHomogeneous_totalHomotopy hF f S S' k h)
    r r' fun h' => hrr' (show r' + 1 = r by omega)
  comm r := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel r (r + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (r + -1) r from by simp),
      operationComplex_d hF Ω S r (r + 1) rfl,
      operationComplex_d hF Ω' S' (r + -1) r (by omega)]
    have e1 := gradedPiece_comp (totalD F Ω S) (totalHomotopy F f S S' k h) 1
      (totalHomogeneous_totalD hF Ω S) r (r + 1) r rfl
    have e2 := gradedPiece_comp (totalHomotopy F f S S' k h) (totalD F Ω' S') (-1)
      (totalHomogeneous_totalHomotopy hF f S S' k h) r (r + -1) r rfl
    have e3 := congrArg (fun a => gradedPiece a r r)
      (totalD_comp_totalHomotopy hF f S S' hS hS' k h)
    refine Eq.trans ?_ (congrArg₂ (· + ·) (congrArg₂ (· + ·) e1.symm e2.symm) rfl)
    refine Eq.trans ?_ (congrArg₂ (· + ·) e3.symm rfl)
    exact (sub_add_cancel _ _).symm

/-- **Homotopies in all slots.**  For a functor additive in each slot, families of chain maps
that are homotopic slot by slot induce homotopic chain maps. -/
theorem nonempty_homotopy_operationMap (hF : IsSlotAdditive F)
    {Ω Ω' : ∀ i, CochainComplex (Mat_ (C i)) ℤ} (f g : ∀ i, Ω i ⟶ Ω' i)
    (S S' : ι → Finset ℤ)
    (hS : ∀ i q, q ∉ S i → Limits.IsZero ((Ω i).X q))
    (hS' : ∀ i q, q ∉ S' i → Limits.IsZero ((Ω' i).X q))
    (h : ∀ i, Homotopy (f i) (g i)) :
    Nonempty (Homotopy (operationMap hF f S S' hS hS') (operationMap hF g S S' hS hS')) := by
  classical
  have key : ∀ J : Finset ι, Nonempty (Homotopy (operationMap hF f S S' hS hS')
      (operationMap hF (fun i => if i ∈ J then g i else f i) S S' hS hS')) := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      have h0 : (fun i => if i ∈ (∅ : Finset ι) then g i else f i) = f := by
        funext i
        rw [if_neg (Finset.notMem_empty i)]
      rw [h0]
      exact ⟨Homotopy.refl _⟩
    | insert k J hk ih =>
      obtain ⟨H⟩ := ih
      have hwk : (fun i => if i ∈ J then g i else f i) k = f k := if_neg hk
      have hupd : (fun i => if i ∈ insert k J then g i else f i) =
          Function.update (fun i => if i ∈ J then g i else f i) k (g k) := by
        funext i
        by_cases hik : i = k
        · subst hik
          rw [Function.update_self, if_pos (Finset.mem_insert_self _ _)]
        · rw [Function.update_of_ne hik]
          simp only [Finset.mem_insert, hik, false_or]
      rw [hupd]
      exact ⟨H.trans (operationHomotopy hF (fun i => if i ∈ J then g i else f i) S S' hS hS' k
        ((Homotopy.ofEq hwk).trans (h k)))⟩
  have huniv : (fun i => if i ∈ (Finset.univ : Finset ι) then g i else f i) = g := by
    funext i
    rw [if_pos (Finset.mem_univ i)]
  have h1 := key Finset.univ
  rwa [huniv] at h1

end Maps

/-! ### The operation on formal complexes -/

section Kom

variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
variable {C' : Type u'} [Category.{v'} C'] [Preadditive C']
variable {F : (∀ i, C i) ⥤ C'}

/-- Outside the finite set `nonzeroDegrees` the chain objects of a formal complex are zero. -/
theorem isZero_of_notMem_nonzeroDegrees {V : Type u} [Category.{v} V] [Preadditive V]
    [Limits.HasZeroObject V] (K : Kom V) (q : ℤ) (hq : q ∉ nonzeroDegrees K) :
    Limits.IsZero (K.obj.X q) := by
  unfold nonzeroDegrees at hq
  rw [Set.Finite.mem_toFinset] at hq
  exact not_not.1 hq

/-- **The operation on morphisms.**  For a functor `F` additive in each slot, a family of chain
maps between formal complexes induces a chain map between their images under the operation
of `F`. -/
noncomputable def complexOperationMap (hF : IsSlotAdditive F) {Ω Ω' : ∀ i, Kom (Mat_ (C i))}
    (f : ∀ i, Ω i ⟶ Ω' i) : complexOperation F Ω ⟶ complexOperation F Ω' :=
  ObjectProperty.homMk (operationMap hF (fun i => (f i).hom) (fun i => nonzeroDegrees (Ω i))
    (fun i => nonzeroDegrees (Ω' i)) (fun i => isZero_of_notMem_nonzeroDegrees (Ω i))
    (fun i => isZero_of_notMem_nonzeroDegrees (Ω' i)))

/-- The operation on morphisms sends identities to the identity. -/
theorem complexOperationMap_id (hF : IsSlotAdditive F) (Ω : ∀ i, Kom (Mat_ (C i))) :
    complexOperationMap hF (fun i => 𝟙 (Ω i)) = 𝟙 (complexOperation F Ω) :=
  ObjectProperty.hom_ext _ (operationMap_id hF (fun i => (Ω i).obj) _
    fun i => isZero_of_notMem_nonzeroDegrees (Ω i))

/-- The operation on morphisms is compatible with composition. -/
theorem complexOperationMap_comp (hF : IsSlotAdditive F) {Ω Ω' Ω'' : ∀ i, Kom (Mat_ (C i))}
    (f : ∀ i, Ω i ⟶ Ω' i) (g : ∀ i, Ω' i ⟶ Ω'' i) :
    complexOperationMap hF (fun i => f i ≫ g i) =
      complexOperationMap hF f ≫ complexOperationMap hF g :=
  ObjectProperty.hom_ext _ (operationMap_comp hF (fun i => (f i).hom) (fun i => (g i).hom)
    _ _ _ (fun i => isZero_of_notMem_nonzeroDegrees (Ω i))
    (fun i => isZero_of_notMem_nonzeroDegrees (Ω' i))
    (fun i => isZero_of_notMem_nonzeroDegrees (Ω'' i))).symm

/-- **The operation of a functor additive in each slot is a functor** from families of formal
complexes to formal complexes. -/
noncomputable def complexOperationFunctor (F : (∀ i, C i) ⥤ C') (hF : IsSlotAdditive F) :
    (∀ i, Kom (Mat_ (C i))) ⥤ Kom (Mat_ C') where
  obj := complexOperation F
  map f := complexOperationMap hF f
  map_id Ω := complexOperationMap_id hF Ω
  map_comp f g := complexOperationMap_comp hF f g

/-- **The operation respects isomorphism**: isomorphic families of formal complexes have
isomorphic images. -/
noncomputable def complexOperationIso (hF : IsSlotAdditive F) {Ω Ω' : ∀ i, Kom (Mat_ (C i))}
    (e : ∀ i, Ω i ≅ Ω' i) : complexOperation F Ω ≅ complexOperation F Ω' where
  hom := complexOperationMap hF fun i => (e i).hom
  inv := complexOperationMap hF fun i => (e i).inv
  hom_inv_id := by
    rw [← complexOperationMap_comp, ← complexOperationMap_id]
    exact congrArg (complexOperationMap hF) (funext fun i => (e i).hom_inv_id)
  inv_hom_id := by
    rw [← complexOperationMap_comp, ← complexOperationMap_id]
    exact congrArg (complexOperationMap hF) (funext fun i => (e i).inv_hom_id)

/-- **The operation respects homotopy**: families of chain maps that are homotopic slot by slot
induce homotopic chain maps. -/
theorem complexOperationMap_homotopic (hF : IsSlotAdditive F) {Ω Ω' : ∀ i, Kom (Mat_ (C i))}
    (f g : ∀ i, Ω i ⟶ Ω' i) (h : ∀ i, Kom.homotopic (Mat_ (C i)) (f i) (g i)) :
    Kom.homotopic (Mat_ C') (complexOperationMap hF f) (complexOperationMap hF g) :=
  nonempty_homotopy_operationMap hF (fun i => (f i).hom) (fun i => (g i).hom) _ _
    (fun i => isZero_of_notMem_nonzeroDegrees (Ω i))
    (fun i => isZero_of_notMem_nonzeroDegrees (Ω' i)) fun i => (h i).some

/-- **The operation respects homotopy equivalence** (Bar-Natan's Theorem 2, part 2): if the
complexes of two families are homotopy equivalent slot by slot, then so are their images under
the operation of a functor additive in each slot. -/
theorem nonempty_homotopyEquiv_complexOperation (hF : IsSlotAdditive F)
    {Ω Ω' : ∀ i, Kom (Mat_ (C i))} (e : ∀ i, HomotopyEquiv (Ω i).obj (Ω' i).obj) :
    Nonempty (HomotopyEquiv (complexOperation F Ω).obj (complexOperation F Ω').obj) := by
  have hS := fun i => isZero_of_notMem_nonzeroDegrees (Ω i)
  have hS' := fun i => isZero_of_notMem_nonzeroDegrees (Ω' i)
  obtain ⟨H1⟩ := nonempty_homotopy_operationMap hF (fun i => (e i).hom ≫ (e i).inv)
    (fun i => 𝟙 (Ω i).obj) _ _ hS hS fun i => (e i).homotopyHomInvId
  obtain ⟨H2⟩ := nonempty_homotopy_operationMap hF (fun i => (e i).inv ≫ (e i).hom)
    (fun i => 𝟙 (Ω' i).obj) _ _ hS' hS' fun i => (e i).homotopyInvHomId
  refine ⟨⟨operationMap hF (fun i => (e i).hom) _ _ hS hS',
    operationMap hF (fun i => (e i).inv) _ _ hS' hS, ?_, ?_⟩⟩
  · exact (Homotopy.ofEq (operationMap_comp hF _ _ _ _ _ hS hS' hS)).trans
      (H1.trans (Homotopy.ofEq (operationMap_id hF _ _ hS)))
  · exact (Homotopy.ofEq (operationMap_comp hF _ _ _ _ _ hS' hS hS')).trans
      (H2.trans (Homotopy.ofEq (operationMap_id hF _ _ hS')))

end Kom

/-! ## Isomorphisms between tensor-type complexes -/

universe v'' u''

/-! ### Isomorphisms of formal direct sums by reindexing -/

section Reindex

variable {A : Type u} [Category.{v} A] [Preadditive A]

open scoped Classical in
/-- The matrix between two formal direct sums with the entry `u a` at `(a, φ a)`, for a map `φ`
of the index sets, and zero elsewhere. -/
noncomputable def matOfMap {M N : Mat_ A} (φ : M.ι → N.ι)
    (u : ∀ a, M.X a ⟶ N.X (φ a)) : M ⟶ N :=
  fun a b => if h : φ a = b then u a ≫ eqToHom (congrArg N.X h) else 0

open scoped Classical in
/-- The matrix between two formal direct sums with the entry `w a` at `(φ a, a)`, for a map `φ`
of the index sets, and zero elsewhere. -/
noncomputable def matOfMapInv {M N : Mat_ A} (φ : M.ι → N.ι)
    (w : ∀ a, N.X (φ a) ⟶ M.X a) : N ⟶ M :=
  fun b a => if h : φ a = b then eqToHom (congrArg N.X h.symm) ≫ w a else 0

/-- The entry of `matOfMap φ u` at `(a, φ a)` is `u a`. -/
theorem matOfMap_apply {M N : Mat_ A} (φ : M.ι → N.ι) (u : ∀ a, M.X a ⟶ N.X (φ a))
    (a : M.ι) : matOfMap φ u a (φ a) = u a := by
  classical
  change (if h : φ a = φ a then u a ≫ eqToHom (congrArg N.X h) else 0) = _
  rw [dif_pos rfl, eqToHom_refl, Category.comp_id]

/-- The entries of `matOfMap φ u` off the graph of `φ` are zero. -/
theorem matOfMap_apply_of_ne {M N : Mat_ A} (φ : M.ι → N.ι) (u : ∀ a, M.X a ⟶ N.X (φ a))
    (a : M.ι) (b : N.ι) (h : φ a ≠ b) : matOfMap φ u a b = 0 := by
  classical
  exact dif_neg h

/-- The entry of `matOfMapInv φ w` at `(φ a, a)` is `w a`. -/
theorem matOfMapInv_apply {M N : Mat_ A} (φ : M.ι → N.ι) (w : ∀ a, N.X (φ a) ⟶ M.X a)
    (a : M.ι) : matOfMapInv φ w (φ a) a = w a := by
  classical
  change (if h : φ a = φ a then eqToHom (congrArg N.X h.symm) ≫ w a else 0) = _
  rw [dif_pos rfl, eqToHom_refl, Category.id_comp]

/-- The entries of `matOfMapInv φ w` off the graph of `φ` are zero. -/
theorem matOfMapInv_apply_of_ne {M N : Mat_ A} (φ : M.ι → N.ι)
    (w : ∀ a, N.X (φ a) ⟶ M.X a) (a : M.ι) (b : N.ι) (h : φ a ≠ b) :
    matOfMapInv φ w b a = 0 := by
  classical
  exact dif_neg h

/-- The isomorphism between two formal direct sums that a bijection `φ` of their index sets and
isomorphisms `u a` between corresponding summands give: the matrix with the entry `u a` at
`(a, φ a)` and zero elsewhere. -/
noncomputable def matIsoOfEquiv {M N : Mat_ A} (φ : M.ι ≃ N.ι)
    (u : ∀ a, M.X a ≅ N.X (φ a)) : M ≅ N where
  hom := matOfMap φ fun a => (u a).hom
  inv := matOfMapInv φ fun a => (u a).inv
  hom_inv_id := by
    classical
    ext a a'
    refine (Mat_.comp_apply _ _ a a').trans ?_
    rw [Finset.sum_eq_single (φ a)]
    · rw [matOfMap_apply]
      by_cases haa : a = a'
      · subst haa
        rw [matOfMapInv_apply, Iso.hom_inv_id]
        exact (Mat_.id_apply_self M a).symm
      · rw [matOfMapInv_apply_of_ne _ _ _ _ fun h => haa (φ.injective h).symm, Limits.comp_zero]
        exact (Mat_.id_apply_of_ne M a a' haa).symm
    · intro b _ hb
      rw [matOfMap_apply_of_ne _ _ _ _ fun h => hb h.symm, Limits.zero_comp]
    · intro h
      exact absurd (Finset.mem_univ _) h
  inv_hom_id := by
    classical
    ext b b'
    obtain ⟨a, rfl⟩ := φ.surjective b
    refine (Mat_.comp_apply _ _ (φ a) b').trans ?_
    rw [Finset.sum_eq_single a]
    · rw [matOfMapInv_apply]
      by_cases hbb : φ a = b'
      · subst hbb
        rw [matOfMap_apply, Iso.inv_hom_id]
        exact (Mat_.id_apply_self N (φ a)).symm
      · rw [matOfMap_apply_of_ne _ _ _ _ hbb, Limits.comp_zero]
        exact (Mat_.id_apply_of_ne N (φ a) b' hbb).symm
    · intro a' _ ha'
      rw [matOfMapInv_apply_of_ne _ _ _ _ fun h => ha' (φ.injective h), Limits.zero_comp]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- The entry of the isomorphism `matIsoOfEquiv φ u` at `(a, φ a)` is `u a`. -/
theorem matIsoOfEquiv_hom_apply {M N : Mat_ A} (φ : M.ι ≃ N.ι)
    (u : ∀ a, M.X a ≅ N.X (φ a)) (a : M.ι) :
    (matIsoOfEquiv φ u).hom a (φ a) = (u a).hom :=
  matOfMap_apply (⇑φ) (fun a => (u a).hom) a

/-- The entries of the isomorphism `matIsoOfEquiv φ u` off the graph of `φ` are zero. -/
theorem matIsoOfEquiv_hom_apply_of_ne {M N : Mat_ A} (φ : M.ι ≃ N.ι)
    (u : ∀ a, M.X a ≅ N.X (φ a)) (a : M.ι) (b : N.ι) (h : φ a ≠ b) :
    (matIsoOfEquiv φ u).hom a b = 0 :=
  matOfMap_apply_of_ne (⇑φ) (fun a => (u a).hom) a b h

/-- Two complexes of formal direct sums are isomorphic when, in the degrees of a set `P`, their
summands correspond under bijections `φ j` of the index sets and isomorphisms `u j a` of the
summands that are compatible with the entries of the differentials, and outside `P` their chain
objects are zero objects. -/
noncomputable def complexIsoOfEquivOn {K L : CochainComplex (Mat_ A) ℤ} (P : ℤ → Prop)
    [DecidablePred P] (hK : ∀ j, ¬ P j → Limits.IsZero (K.X j))
    (hL : ∀ j, ¬ P j → Limits.IsZero (L.X j))
    (φ : ∀ j, P j → ((K.X j).ι ≃ (L.X j).ι))
    (u : ∀ j (hj : P j) a, (K.X j).X a ≅ (L.X j).X (φ j hj a))
    (h : ∀ j (hj : P j) (hj' : P (j + 1)) a b,
      (K.d j (j + 1) : Mat_.Hom _ _) a b ≫ (u (j + 1) hj' b).hom =
        (u j hj a).hom ≫ (L.d j (j + 1) : Mat_.Hom _ _) (φ j hj a) (φ (j + 1) hj' b)) :
    K ≅ L :=
  HomologicalComplex.Hom.isoOfComponents
    (fun j => if hj : P j then matIsoOfEquiv (φ j hj) (u j hj) else (hK j hj).iso (hL j hj)) (by
    classical
    intro i j hij
    obtain rfl : i + 1 = j := hij
    by_cases hi : P i
    · by_cases hi' : P (i + 1)
      · rw [dif_pos hi, dif_pos hi']
        ext a c
        obtain ⟨b, rfl⟩ := (φ (i + 1) hi').surjective c
        refine (Mat_.comp_apply _ _ a (φ (i + 1) hi' b)).trans (Eq.trans ?_
          (Mat_.comp_apply _ _ a (φ (i + 1) hi' b)).symm)
        rw [Finset.sum_eq_single (φ i hi a), Finset.sum_eq_single b]
        · rw [matIsoOfEquiv_hom_apply, matIsoOfEquiv_hom_apply]
          exact (h i hi hi' a b).symm
        · intro b' _ hb'
          rw [matIsoOfEquiv_hom_apply_of_ne _ _ _ _ fun h' =>
            hb' ((φ (i + 1) hi').injective h'), Limits.comp_zero]
        · intro h'
          exact absurd (Finset.mem_univ _) h'
        · intro b' _ hb'
          rw [matIsoOfEquiv_hom_apply_of_ne _ _ _ _ fun h' => hb' h'.symm, Limits.zero_comp]
        · intro h'
          exact absurd (Finset.mem_univ _) h'
      · exact (hL (i + 1) hi').eq_of_tgt _ _
    · exact (hK i hi).eq_of_src _ _)

/-- Two complexes of formal direct sums are isomorphic when their summands correspond degree by
degree under bijections `φ j` of the index sets and isomorphisms `u j a` of the summands that
are compatible with the entries of the differentials. -/
noncomputable def complexIsoOfEquiv {K L : CochainComplex (Mat_ A) ℤ}
    (φ : ∀ j, (K.X j).ι ≃ (L.X j).ι) (u : ∀ j a, (K.X j).X a ≅ (L.X j).X (φ j a))
    (h : ∀ j a b, (K.d j (j + 1) : Mat_.Hom _ _) a b ≫ (u (j + 1) b).hom =
      (u j a).hom ≫ (L.d j (j + 1) : Mat_.Hom _ _) (φ j a) (φ (j + 1) b)) : K ≅ L :=
  complexIsoOfEquivOn (fun _ => True) (fun _ hj => absurd trivial hj)
    (fun _ hj => absurd trivial hj) (fun j _ => φ j) (fun j _ => u j) (fun j _ _ => h j)

end Reindex

/-! ### Entries of tensor-type complexes -/

section Entries

/-- A family that agrees with a family `d` at one index and with a family `δ` elsewhere is `δ`
with one member replaced. -/
theorem ite_family_eq_update {α : Type*} [DecidableEq α] {β : α → Type*} (d δ : ∀ a, β a)
    (a : α) : (fun a' => if a' = a then d a' else δ a') = Function.update δ a (d a) := by
  funext a'
  by_cases h : a' = a
  · subst h
    rw [if_pos rfl, Function.update_self]
  · rw [if_neg h, Function.update_of_ne h]

variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
variable {C' : Type u'} [Category.{v'} C'] [Preadditive C']
variable {F : (∀ i, C i) ⥤ C'}

/-- The prescribed entry of the differential of a tensor-type complex, with the families "the
differential in one slot, identity entries in the others" written as the family of identity
entries with one member replaced. -/
theorem operationEntry_eq_sum_update (F : (∀ i, C i) ⥤ C')
    (Ω : ∀ i, CochainComplex (Mat_ (C i)) ℤ) (S : ι → Finset ℤ)
    (x y : ∀ i, (flatObj (Ω i) (S i)).ι) :
    operationEntry F Ω S x y = ∑ i, operationSign (fun l => ((x l).1 : ℤ)) i •
      F.map (Function.update (fun l => (𝟙 (flatObj (Ω l) (S l)) : Mat_.Hom _ _) (x l) (y l)) i
          (flatD (Ω i) (S i) (x i) (y i)) :
        (fun l => (flatObj (Ω l) (S l)).X (x l)) ⟶
          (fun l => (flatObj (Ω l) (S l)).X (y l))) := by
  unfold operationEntry
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ite_family_eq_update (fun l => flatD (Ω l) (S l) (x l) (y l))
    (fun l => (𝟙 (flatObj (Ω l) (S l)) : Mat_.Hom _ _) (x l) (y l)) i]

/-- The entries of the differentials of a tensor-type complex, between any two degrees, are the
prescribed entries. -/
theorem operationComplex_d_apply (hF : IsSlotAdditive F)
    (Ω : ∀ i, CochainComplex (Mat_ (C i)) ℤ) (S : ι → Finset ℤ) (p p' : ℤ)
    (α : (operationObj F Ω S p).ι) (β : (operationObj F Ω S p').ι) :
    ((operationComplex F Ω S).d p p' : Mat_.Hom _ _) α β = operationEntry F Ω S α.1 β.1 := by
  by_cases h : p + 1 = p'
  · exact (congrFun (congrFun (operationComplex_d hF Ω S p p' h) α) β).trans
      (totalD_apply hF Ω S α.1 β.1)
  · have h0 : (operationComplex F Ω S).d p p' = 0 := (operationComplex F Ω S).shape _ _ h
    have h1 : totalD F Ω S α.1 β.1 = 0 := by
      by_contra hne
      have h2 := totalHomogeneous_totalD hF Ω S α.1 β.1 hne
      unfold totalDegree at h2
      rw [α.2, β.2] at h2
      exact h h2.symm
    rw [← totalD_apply hF, h1]
    exact congrFun (congrFun h0 α) β

/-- A summand of a flattened tensor-type complex is determined by the summands it chooses. -/
theorem flatObj_operationComplex_ext (F : (∀ i, C i) ⥤ C')
    (Ω : ∀ i, CochainComplex (Mat_ (C i)) ℤ) (S : ι → Finset ℤ) (S' : Finset ℤ)
    (α β : (flatObj (operationComplex F Ω S) S').ι)
    (h : (α.2 : (operationObj F Ω S α.1).ι).1 = (β.2 : (operationObj F Ω S β.1).ι).1) :
    α = β := by
  obtain ⟨⟨p, hp⟩, ⟨w, hw⟩⟩ := α
  obtain ⟨⟨p', hp'⟩, ⟨w', hw'⟩⟩ := β
  obtain rfl : w = w' := h
  obtain rfl : p = p' := hw.symm.trans hw'
  rfl

/-- The entries of the flattened differential of a tensor-type complex are the prescribed
entries. -/
theorem flatD_operationComplex (hF : IsSlotAdditive F) (Ω : ∀ i, CochainComplex (Mat_ (C i)) ℤ)
    (S : ι → Finset ℤ) (S' : Finset ℤ) (α β : (flatObj (operationComplex F Ω S) S').ι) :
    flatD (operationComplex F Ω S) S' α β =
      operationEntry F Ω S (α.2 : (operationObj F Ω S α.1).ι).1
        (β.2 : (operationObj F Ω S β.1).ι).1 :=
  operationComplex_d_apply hF Ω S α.1 β.1 α.2 β.2

/-- The entries of the identity of a flattened tensor-type complex are the values of the functor
at the families of identity entries. -/
theorem id_flatObj_operationComplex (hF : IsSlotAdditive F)
    (Ω : ∀ i, CochainComplex (Mat_ (C i)) ℤ) (S : ι → Finset ℤ) (S' : Finset ℤ)
    (α β : (flatObj (operationComplex F Ω S) S').ι) :
    (𝟙 (flatObj (operationComplex F Ω S) S') : Mat_.Hom _ _) α β =
      F.map ((fun i => (𝟙 (flatObj (Ω i) (S i)) : Mat_.Hom _ _)
          ((α.2 : (operationObj F Ω S α.1).ι).1 i)
          ((β.2 : (operationObj F Ω S β.1).ι).1 i) :
        ∀ i, (flatObj (Ω i) (S i)).X ((α.2 : (operationObj F Ω S α.1).ι).1 i) ⟶
          (flatObj (Ω i) (S i)).X ((β.2 : (operationObj F Ω S β.1).ι).1 i)) :
        (fun i => (flatObj (Ω i) (S i)).X ((α.2 : (operationObj F Ω S α.1).ι).1 i)) ⟶
          (fun i => (flatObj (Ω i) (S i)).X ((β.2 : (operationObj F Ω S β.1).ι).1 i))) := by
  by_cases h : α = β
  · subst h
    refine (Mat_.id_apply_self _ α).trans (Eq.trans (F.map_id _).symm ?_)
    exact congrArg F.map (funext fun i => (Mat_.id_apply_self _ _).symm)
  · have hne : ∃ i, (α.2 : (operationObj F Ω S α.1).ι).1 i ≠
        (β.2 : (operationObj F Ω S β.1).ι).1 i := by
      by_contra hcon
      push Not at hcon
      exact h (flatObj_operationComplex_ext F Ω S S' α β (funext hcon))
    obtain ⟨i, hi⟩ := hne
    refine (Mat_.id_apply_of_ne _ α β h).trans (Eq.symm ?_)
    exact hF.map_eq_zero _ i (Mat_.id_apply_of_ne _ _ _ hi)

/-- The set of the total degrees of the families of summands, one of each complex. -/
noncomputable def totalDegrees (Ω : ∀ i, CochainComplex (Mat_ (C i)) ℤ)
    (S : ι → Finset ℤ) : Finset ℤ :=
  Finset.univ.image fun w : ∀ i, (flatObj (Ω i) (S i)).ι => ∑ i, ((w i).1 : ℤ)

/-- The total degree of a family of summands belongs to `totalDegrees`. -/
theorem mem_totalDegrees (Ω : ∀ i, CochainComplex (Mat_ (C i)) ℤ) (S : ι → Finset ℤ)
    (w : ∀ i, (flatObj (Ω i) (S i)).ι) : ∑ i, ((w i).1 : ℤ) ∈ totalDegrees Ω S :=
  Finset.mem_image_of_mem _ (Finset.mem_univ w)

/-- A tensor-type complex is zero in the degrees that are not total degrees of families of
summands. -/
theorem isZero_operationComplex_X_of_notMem (F : (∀ i, C i) ⥤ C')
    (Ω : ∀ i, CochainComplex (Mat_ (C i)) ℤ) (S : ι → Finset ℤ) (q : ℤ)
    (hq : q ∉ totalDegrees Ω S) : Limits.IsZero ((operationComplex F Ω S).X q) := by
  have hempty : IsEmpty (operationObj F Ω S q).ι :=
    ⟨fun x => hq (x.2 ▸ mem_totalDegrees Ω S x.1)⟩
  change Limits.IsZero (operationObj F Ω S q)
  exact ⟨fun _ => ⟨⟨⟨fun i => isEmptyElim i⟩, fun _ => by
      ext i
      exact isEmptyElim i⟩⟩,
    fun _ => ⟨⟨⟨fun _ j => isEmptyElim j⟩, fun _ => by
      ext _ j
      exact isEmptyElim j⟩⟩⟩

end Entries

/-! ### Naturally isomorphic functors -/

section Congr

variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
variable {C' : Type u'} [Category.{v'} C'] [Preadditive C']
variable {F F' : (∀ i, C i) ⥤ C'}

omit [Fintype ι] in
/-- A functor naturally isomorphic to a functor additive in each slot is additive in each
slot. -/
theorem IsSlotAdditive.of_iso (hF : IsSlotAdditive F) (α : F ≅ F') : IsSlotAdditive F' := by
  intro X Y f i g h
  have key : ∀ m : X ⟶ Y, F'.map m = α.inv.app X ≫ F.map m ≫ α.hom.app Y := by
    intro m
    rw [α.hom.naturality, Iso.inv_hom_id_app_assoc]
  rw [key, key, key, hF X Y f i g h, Preadditive.add_comp, Preadditive.comp_add]

/-- Naturally isomorphic functors additive in each slot induce isomorphic tensor-type
complexes. -/
noncomputable def operationComplexCongr (hF : IsSlotAdditive F) (hF' : IsSlotAdditive F')
    (α : F ≅ F') (Ω : ∀ i, CochainComplex (Mat_ (C i)) ℤ) (S : ι → Finset ℤ) :
    operationComplex F Ω S ≅ operationComplex F' Ω S :=
  complexIsoOfEquiv (K := operationComplex F Ω S) (L := operationComplex F' Ω S)
    (fun _ => Equiv.refl _)
    (fun _ x => α.app fun i => (flatObj (Ω i) (S i)).X (x.1 i))
    (by
      intro j a b
      have hK : ((operationComplex F Ω S).d j (j + 1) : Mat_.Hom _ _) a b =
          operationEntry F Ω S a.1 b.1 :=
        (congrFun (congrFun (operationComplex_d hF Ω S j (j + 1) rfl) a) b).trans
          (totalD_apply hF Ω S a.1 b.1)
      have hL : ((operationComplex F' Ω S).d j (j + 1) : Mat_.Hom _ _) a b =
          operationEntry F' Ω S a.1 b.1 :=
        (congrFun (congrFun (operationComplex_d hF' Ω S j (j + 1) rfl) a) b).trans
          (totalD_apply hF' Ω S a.1 b.1)
      refine (congrArg (fun m => m ≫ _) hK).trans (Eq.trans ?_
        (congrArg (fun m => _ ≫ m) hL.symm))
      unfold operationEntry
      refine (Preadditive.sum_comp _ _ _).trans (Eq.trans ?_ (Preadditive.comp_sum _ _ _).symm)
      refine Finset.sum_congr rfl fun i _ => ?_
      refine (Preadditive.zsmul_comp _ _ _).trans (Eq.trans ?_ (Preadditive.comp_zsmul _ _ _).symm)
      exact congrArg (_ • ·) (α.hom.naturality _))

/-- Naturally isomorphic functors additive in each slot induce isomorphic operations on formal
complexes. -/
noncomputable def complexOperationCongr (hF : IsSlotAdditive F) (hF' : IsSlotAdditive F')
    (α : F ≅ F') (Ω : ∀ i, Kom (Mat_ (C i))) :
    complexOperation F Ω ≅ complexOperation F' Ω :=
  ObjectProperty.isoMk _ (operationComplexCongr hF hF' α _ _)

end Congr

/-! ### Composite functors -/

section Sigma

variable {κ : Type} [Fintype κ] [LinearOrder κ]
variable {J : κ → Type} [∀ i, Fintype (J i)] [∀ i, LinearOrder (J i)]
variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {C : ι → Type u} [∀ a, Category.{v} (C a)] [∀ a, Preadditive (C a)]
variable {D : κ → Type u'} [∀ i, Category.{v'} (D i)] [∀ i, Preadditive (D i)]
variable {E : Type u''} [Category.{v''} E] [Preadditive E]
variable (e : (Σ i, J i) ≃ ι)

/-- The composite of a functor `G` on a product of categories with functors `F i` into the
factors, each of them on a product of categories again: a functor on the product over all pairs
`(i, j)` of a slot of `G` and a slot of `F i`, the pairs being listed by the equivalence `e`. -/
def sigmaComp (F : ∀ i, (∀ j, C (e ⟨i, j⟩)) ⥤ D i) (G : (∀ i, D i) ⥤ E) :
    (∀ a, C a) ⥤ E where
  obj X := G.obj fun i => (F i).obj fun j => X (e ⟨i, j⟩)
  map {X Y} f := G.map ((fun i => (F i).map ((fun j => f (e ⟨i, j⟩) :
        ∀ j, X (e ⟨i, j⟩) ⟶ Y (e ⟨i, j⟩)) :
      (fun j => X (e ⟨i, j⟩)) ⟶ (fun j => Y (e ⟨i, j⟩))) :
      ∀ i, (F i).obj (fun j => X (e ⟨i, j⟩)) ⟶ (F i).obj (fun j => Y (e ⟨i, j⟩))) :
    (fun i => (F i).obj fun j => X (e ⟨i, j⟩)) ⟶
      (fun i => (F i).obj fun j => Y (e ⟨i, j⟩)))
  map_id X := by
    refine Eq.trans (congrArg G.map (funext fun i => ?_)) (G.map_id _)
    exact (F i).map_id _
  map_comp f g := by
    refine Eq.trans (congrArg G.map (funext fun i => ?_)) (G.map_comp _ _)
    exact (F i).map_comp _ _

variable {F : ∀ i, (∀ j, C (e ⟨i, j⟩)) ⥤ D i} {G : (∀ i, D i) ⥤ E}

omit [Fintype κ] [∀ i, Fintype (J i)] [Fintype ι] [∀ a, Preadditive (C a)]
  [∀ i, Preadditive (D i)] [Preadditive E] in
/-- The value of the composite functor at a family of morphisms with one member replaced. -/
theorem sigmaComp_map_update {X Y : ∀ a, C a} (f : ∀ a, X a ⟶ Y a) (i : κ) (j : J i)
    (m : X (e ⟨i, j⟩) ⟶ Y (e ⟨i, j⟩)) :
    (sigmaComp e F G).map (Function.update f (e ⟨i, j⟩) m : X ⟶ Y) =
      G.map (Function.update (fun i' => (F i').map ((fun j' => f (e ⟨i', j'⟩) :
            ∀ j', X (e ⟨i', j'⟩) ⟶ Y (e ⟨i', j'⟩)) :
          (fun j' => X (e ⟨i', j'⟩)) ⟶ (fun j' => Y (e ⟨i', j'⟩)))) i
        ((F i).map (Function.update (fun j' => f (e ⟨i, j'⟩)) j m :
          (fun j' => X (e ⟨i, j'⟩)) ⟶ (fun j' => Y (e ⟨i, j'⟩)))) :
        (fun i => (F i).obj fun j => X (e ⟨i, j⟩)) ⟶
          (fun i => (F i).obj fun j => Y (e ⟨i, j⟩))) := by
  refine congrArg G.map (funext fun i' => ?_)
  by_cases hi : i' = i
  · subst hi
    rw [Function.update_self]
    refine congrArg (F i').map (funext fun j' => ?_)
    by_cases hj : j' = j
    · subst hj
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hj, Function.update_of_ne]
      exact fun h => hj (by cases e.injective h; rfl)
  · rw [Function.update_of_ne hi]
    refine congrArg (F i').map (funext fun j' => ?_)
    rw [Function.update_of_ne]
    exact fun h => hi (congrArg Sigma.fst (e.injective h))

omit [Fintype κ] [∀ i, Fintype (J i)] [Fintype ι] in
/-- The composite of functors additive in each slot is additive in each slot. -/
theorem isSlotAdditive_sigmaComp (hF : ∀ i, IsSlotAdditive (F i)) (hG : IsSlotAdditive G) :
    IsSlotAdditive (sigmaComp e F G) := by
  intro X Y f a g h
  obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective a
  rw [sigmaComp_map_update, sigmaComp_map_update, sigmaComp_map_update, hF i, hG]
  rfl

variable (he₁ : ∀ (i i' : κ) (j : J i) (j' : J i'), i < i' → e ⟨i, j⟩ < e ⟨i', j'⟩)
  (he₂ : ∀ (i : κ) (j j' : J i), j < j' → e ⟨i, j⟩ < e ⟨i, j'⟩)

include he₁ he₂ in
/-- The sum over the slots before the slot of the pair `(i, j)`, when the pairs are listed
lexicographically: all pairs with first component before `i`, and the pairs `(i, j')` with `j'`
before `j`. -/
theorem sum_filter_lt_sigma (f : ι → ℤ) (i : κ) (j : J i) :
    ∑ a ∈ Finset.univ.filter (· < e ⟨i, j⟩), f a =
      ∑ l ∈ Finset.univ.filter (· < i), ∑ j', f (e ⟨l, j'⟩) +
        ∑ j' ∈ Finset.univ.filter (· < j), f (e ⟨i, j'⟩) := by
  have h2 : ∀ l, (∑ j', if e ⟨l, j'⟩ < e ⟨i, j⟩ then f (e ⟨l, j'⟩) else 0) =
      (if l < i then ∑ j', f (e ⟨l, j'⟩) else 0) +
        (if l = i then ∑ j' ∈ Finset.univ.filter (· < j), f (e ⟨i, j'⟩) else 0) := by
    intro l
    rcases lt_trichotomy l i with hl | hl | hl
    · rw [if_pos hl, if_neg (ne_of_lt hl), add_zero]
      exact Finset.sum_congr rfl fun j' _ => if_pos (he₁ l i j' j hl)
    · subst hl
      rw [if_neg (lt_irrefl l), if_pos rfl, zero_add, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rcases lt_trichotomy j' j with hj | hj | hj
      · rw [if_pos hj, if_pos (he₂ l j' j hj)]
      · subst hj
        rw [if_neg (lt_irrefl j'), if_neg (lt_irrefl _)]
      · rw [if_neg (not_lt_of_gt hj), if_neg (not_lt_of_gt (he₂ l j j' hj))]
    · rw [if_neg (not_lt_of_gt hl), if_neg (ne_of_gt hl), add_zero]
      exact Finset.sum_eq_zero fun j' _ => if_neg (not_lt_of_gt (he₁ i l j j' hl))
  rw [Finset.sum_filter, ← Equiv.sum_comp e, Fintype.sum_sigma,
    Finset.sum_congr rfl fun l _ => h2 l, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i), ← Finset.sum_filter]

include he₁ he₂ in
/-- The sign of a slot of the composite functor is the product of the signs of the two
levels. -/
theorem operationSign_sigma (r : ι → ℤ) (i : κ) (j : J i) :
    operationSign r (e ⟨i, j⟩) =
      operationSign (fun l => ∑ j', r (e ⟨l, j'⟩)) i *
        operationSign (fun j' => r (e ⟨i, j'⟩)) j := by
  unfold operationSign
  rw [neg_one_pow_natAbs, neg_one_pow_natAbs, neg_one_pow_natAbs, ← Units.val_mul,
    ← Int.negOnePow_add, sum_filter_lt_sigma e he₁ he₂ r i j]

omit [∀ a, Preadditive (C a)] in
include he₁ he₂ in
/-- **The sign rule is compatible with composition of functors.**  The signed sum over all slots
of the composite functor, of its values at a family with one member replaced, is the signed sum
over the slots of `G` of the values of `G` at the family of the values of the `F l`, with the
member `i` replaced by the corresponding signed sum over the slots of `F i`. -/
theorem sum_sigmaComp_map_update (hG : IsSlotAdditive G)
    {X Y : ∀ a, C a} (d δ : ∀ a, X a ⟶ Y a) (r : ι → ℤ) :
    ∑ a, operationSign r a • (sigmaComp e F G).map (Function.update δ a (d a) : X ⟶ Y) =
      ∑ i, operationSign (fun l => ∑ j, r (e ⟨l, j⟩)) i •
        G.map (Function.update (fun l => (F l).map ((fun j' => δ (e ⟨l, j'⟩) :
              ∀ j', X (e ⟨l, j'⟩) ⟶ Y (e ⟨l, j'⟩)) :
            (fun j' => X (e ⟨l, j'⟩)) ⟶ (fun j' => Y (e ⟨l, j'⟩)))) i
          (∑ j, operationSign (fun j' => r (e ⟨i, j'⟩)) j •
            (F i).map (Function.update (fun j' => δ (e ⟨i, j'⟩)) j (d (e ⟨i, j⟩)) :
              (fun j' => X (e ⟨i, j'⟩)) ⟶ (fun j' => Y (e ⟨i, j'⟩)))) :
          (fun l => (F l).obj fun j' => X (e ⟨l, j'⟩)) ⟶
            (fun l => (F l).obj fun j' => Y (e ⟨l, j'⟩))) := by
  rw [← Equiv.sum_comp e, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hG.map_update_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hG.map_update_zsmul, smul_smul, ← operationSign_sigma e he₁ he₂ r i j,
    sigmaComp_map_update]
  rfl

variable (Ω : ∀ a, CochainComplex (Mat_ (C a)) ℤ) (S : ι → Finset ℤ)
  (S' : κ → Finset ℤ)

/-- The family of summands of the inner tensor-type complexes that a family of summands of all
the complexes gives: in the slot `i` of `G`, the summand of the tensor-type complex of `F i`
that chooses the given summands of the complexes of the pairs `(i, j)`. -/
def sigmaFamily (F : ∀ i, (∀ j, C (e ⟨i, j⟩)) ⥤ D i)
    (hS' : ∀ i (w : ∀ j, (flatObj (Ω (e ⟨i, j⟩)) (S (e ⟨i, j⟩))).ι),
      ∑ j, ((w j).1 : ℤ) ∈ S' i)
    (x : ∀ a, (flatObj (Ω a) (S a)).ι) (i : κ) :
    (flatObj (operationComplex (F i) (fun j => Ω (e ⟨i, j⟩)) (fun j => S (e ⟨i, j⟩)))
      (S' i)).ι :=
  ⟨⟨∑ j, ((x (e ⟨i, j⟩)).1 : ℤ), hS' i _⟩,
    (⟨fun j => x (e ⟨i, j⟩), rfl⟩ : (operationObj (F i) (fun j => Ω (e ⟨i, j⟩))
      (fun j => S (e ⟨i, j⟩)) (∑ j, ((x (e ⟨i, j⟩)).1 : ℤ))).ι)⟩

include he₁ he₂ in
/-- **The prescribed entries of the two tensor-type complexes agree**: the complex of the
composite functor, and the complex of `G` on the tensor-type complexes of the `F i`. -/
theorem operationEntry_sigmaComp (hF : ∀ i, IsSlotAdditive (F i)) (hG : IsSlotAdditive G)
    (hS' : ∀ i (w : ∀ j, (flatObj (Ω (e ⟨i, j⟩)) (S (e ⟨i, j⟩))).ι),
      ∑ j, ((w j).1 : ℤ) ∈ S' i)
    (x y : ∀ a, (flatObj (Ω a) (S a)).ι) :
    operationEntry (sigmaComp e F G) Ω S x y =
      operationEntry G (fun i => operationComplex (F i) (fun j => Ω (e ⟨i, j⟩))
        (fun j => S (e ⟨i, j⟩))) S' (sigmaFamily e Ω S S' F hS' x)
        (sigmaFamily e Ω S S' F hS' y) := by
  rw [operationEntry_eq_sum_update, operationEntry_eq_sum_update]
  refine (sum_sigmaComp_map_update e he₁ he₂ hG
    (fun a => flatD (Ω a) (S a) (x a) (y a))
    (fun a => (𝟙 (flatObj (Ω a) (S a)) : Mat_.Hom _ _) (x a) (y a))
    (fun a => ((x a).1 : ℤ))).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (fun l => (𝟙 (flatObj (operationComplex (F l) (fun j => Ω (e ⟨l, j⟩))
      (fun j => S (e ⟨l, j⟩))) (S' l)) : Mat_.Hom _ _) (sigmaFamily e Ω S S' F hS' x l)
        (sigmaFamily e Ω S S' F hS' y l)) =
      fun l => (F l).map ((fun j' => (𝟙 (flatObj (Ω (e ⟨l, j'⟩)) (S (e ⟨l, j'⟩))) :
          Mat_.Hom _ _) (x (e ⟨l, j'⟩)) (y (e ⟨l, j'⟩)) :
        ∀ j', (flatObj (Ω (e ⟨l, j'⟩)) (S (e ⟨l, j'⟩))).X (x (e ⟨l, j'⟩)) ⟶
          (flatObj (Ω (e ⟨l, j'⟩)) (S (e ⟨l, j'⟩))).X (y (e ⟨l, j'⟩))) :
        (fun j' => (flatObj (Ω (e ⟨l, j'⟩)) (S (e ⟨l, j'⟩))).X (x (e ⟨l, j'⟩))) ⟶
          (fun j' => (flatObj (Ω (e ⟨l, j'⟩)) (S (e ⟨l, j'⟩))).X (y (e ⟨l, j'⟩)))) :=
    funext fun l => id_flatObj_operationComplex (hF l) _ _ (S' l) _ _
  have h2 : flatD (operationComplex (F i) (fun j => Ω (e ⟨i, j⟩)) (fun j => S (e ⟨i, j⟩)))
      (S' i) (sigmaFamily e Ω S S' F hS' x i) (sigmaFamily e Ω S S' F hS' y i) =
      ∑ j, operationSign (fun j' => ((x (e ⟨i, j'⟩)).1 : ℤ)) j •
        (F i).map (Function.update (fun j' =>
            (𝟙 (flatObj (Ω (e ⟨i, j'⟩)) (S (e ⟨i, j'⟩))) : Mat_.Hom _ _)
              (x (e ⟨i, j'⟩)) (y (e ⟨i, j'⟩))) j
          (flatD (Ω (e ⟨i, j⟩)) (S (e ⟨i, j⟩)) (x (e ⟨i, j⟩)) (y (e ⟨i, j⟩))) :
          (fun j' => (flatObj (Ω (e ⟨i, j'⟩)) (S (e ⟨i, j'⟩))).X (x (e ⟨i, j'⟩))) ⟶
            (fun j' => (flatObj (Ω (e ⟨i, j'⟩)) (S (e ⟨i, j'⟩))).X (y (e ⟨i, j'⟩)))) :=
    (flatD_operationComplex (hF i) _ _ (S' i) _ _).trans
      (operationEntry_eq_sum_update (F i) _ _ _ _)
  rw [h1, h2]
  rfl

variable (hS' : ∀ i (w : ∀ j, (flatObj (Ω (e ⟨i, j⟩)) (S (e ⟨i, j⟩))).ι),
  ∑ j, ((w j).1 : ℤ) ∈ S' i)

/-- The summand of the tensor-type complex of `G` on the tensor-type complexes of the `F i` that
corresponds to a summand of the tensor-type complex of the composite functor. -/
def sigmaIndex (F : ∀ i, (∀ j, C (e ⟨i, j⟩)) ⥤ D i) (G : (∀ i, D i) ⥤ E) (r : ℤ)
    (x : (operationObj (sigmaComp e F G) Ω S r).ι) :
    (operationObj G (fun i => operationComplex (F i) (fun j => Ω (e ⟨i, j⟩))
      (fun j => S (e ⟨i, j⟩))) S' r).ι :=
  ⟨sigmaFamily e Ω S S' F hS' x.1, by
    have h := x.2
    rw [← Equiv.sum_comp e, Fintype.sum_sigma] at h
    exact h⟩

omit [Preadditive E] in
/-- The summands of the two tensor-type complexes correspond bijectively. -/
theorem sigmaIndex_bijective (F : ∀ i, (∀ j, C (e ⟨i, j⟩)) ⥤ D i) (G : (∀ i, D i) ⥤ E)
    (r : ℤ) : Function.Bijective (sigmaIndex e Ω S S' hS' F G r) := by
  constructor
  · intro x x' h
    refine Subtype.ext (funext fun a => ?_)
    obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective a
    have h1 := congrFun (congrArg Subtype.val h) i
    exact congrFun (congrArg (fun α : (flatObj (operationComplex (F i) (fun j => Ω (e ⟨i, j⟩))
      (fun j => S (e ⟨i, j⟩))) (S' i)).ι =>
        (α.2 : (operationObj (F i) (fun j => Ω (e ⟨i, j⟩))
          (fun j => S (e ⟨i, j⟩)) α.1).ι).1)
      h1) j
  · intro y
    let w : ∀ a, (flatObj (Ω a) (S a)).ι :=
      Equiv.piCongrLeft (fun a => (flatObj (Ω a) (S a)).ι) e
        (fun z => ((y.1 z.1).2 : (operationObj (F z.1) (fun j => Ω (e ⟨z.1, j⟩))
          (fun j => S (e ⟨z.1, j⟩)) (y.1 z.1).1).ι).1 z.2)
    have hw : ∀ i j, w (e ⟨i, j⟩) =
        ((y.1 i).2 : (operationObj (F i) (fun j => Ω (e ⟨i, j⟩))
          (fun j => S (e ⟨i, j⟩)) (y.1 i).1).ι).1 j := fun i j =>
      Equiv.piCongrLeft_apply_apply (fun a => (flatObj (Ω a) (S a)).ι) e _ ⟨i, j⟩
    have hsum : ∑ a, ((w a).1 : ℤ) = r := by
      rw [← Equiv.sum_comp e, Fintype.sum_sigma, ← y.2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← ((y.1 i).2 : (operationObj (F i) (fun j => Ω (e ⟨i, j⟩))
        (fun j => S (e ⟨i, j⟩)) (y.1 i).1).ι).2]
      exact Finset.sum_congr rfl fun j _ => by rw [hw i j]
    refine ⟨⟨w, hsum⟩, Subtype.ext (funext fun i => ?_)⟩
    exact flatObj_operationComplex_ext (F i) _ _ (S' i) _ _ (funext fun j => hw i j)

variable {Ω S S'}

/-- **The operation of a composite functor.**  For functors additive in each slot, the
tensor-type complex that the composite of `G` with the functors `F i` induces on a family of
complexes is isomorphic to the tensor-type complex that `G` induces on the tensor-type complexes
induced by the `F i`, provided the pairs `(i, j)` are listed lexicographically. -/
noncomputable def operationComplexSigmaIso (hF : ∀ i, IsSlotAdditive (F i))
    (hG : IsSlotAdditive G) :
    operationComplex (sigmaComp e F G) Ω S ≅
      operationComplex G (fun i => operationComplex (F i) (fun j => Ω (e ⟨i, j⟩))
        (fun j => S (e ⟨i, j⟩))) S' :=
  complexIsoOfEquiv (K := operationComplex (sigmaComp e F G) Ω S)
    (L := operationComplex G (fun i => operationComplex (F i) (fun j => Ω (e ⟨i, j⟩))
      (fun j => S (e ⟨i, j⟩))) S')
    (fun r => Equiv.ofBijective (sigmaIndex e Ω S S' hS' F G r)
      (sigmaIndex_bijective e Ω S S' hS' F G r))
    (fun r x => Iso.refl ((sigmaComp e F G).obj fun a => (flatObj (Ω a) (S a)).X (x.1 a)))
    (by
      intro r a b
      have hK := operationComplex_d_apply (isSlotAdditive_sigmaComp e hF hG) Ω S r (r + 1) a b
      have hL := operationComplex_d_apply hG (fun i => operationComplex (F i)
        (fun j => Ω (e ⟨i, j⟩)) (fun j => S (e ⟨i, j⟩))) S' r (r + 1)
        (sigmaIndex e Ω S S' hS' F G r a) (sigmaIndex e Ω S S' hS' F G (r + 1) b)
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact hK.trans ((operationEntry_sigmaComp e he₁ he₂ Ω S S' hF hG hS' a.1 b.1).trans
        hL.symm))

/-- **The operations compose** (associativity of the operations on formal complexes): for
functors additive in each slot, the operation of the composite of `G` with the functors `F i`
is, up to isomorphism, the operation of `G` applied to the results of the operations of the
`F i`, provided the pairs `(i, j)` are listed lexicographically. -/
noncomputable def complexOperationSigmaIso (hF : ∀ i, IsSlotAdditive (F i))
    (hG : IsSlotAdditive G) (Ω : ∀ a, Kom (Mat_ (C a))) :
    complexOperation (sigmaComp e F G) Ω ≅
      complexOperation G (fun i => complexOperation (F i) (fun j => Ω (e ⟨i, j⟩))) :=
  ObjectProperty.isoMk _
    ((operationComplexSigmaIso e he₁ he₂ (Ω := fun a => (Ω a).obj)
        (S := fun a => nonzeroDegrees (Ω a))
        (S' := fun i => totalDegrees (fun j => (Ω (e ⟨i, j⟩)).obj)
          (fun j => nonzeroDegrees (Ω (e ⟨i, j⟩))))
        (fun i w => mem_totalDegrees (fun j => (Ω (e ⟨i, j⟩)).obj)
          (fun j => nonzeroDegrees (Ω (e ⟨i, j⟩))) w) hF hG).trans
      (operationComplexIso hG
        (fun i => operationComplex (F i) (fun j => (Ω (e ⟨i, j⟩)).obj)
          (fun j => nonzeroDegrees (Ω (e ⟨i, j⟩))))
        (fun i => totalDegrees (fun j => (Ω (e ⟨i, j⟩)).obj)
          (fun j => nonzeroDegrees (Ω (e ⟨i, j⟩))))
        (fun i => nonzeroDegrees (complexOperation (F i) fun j => Ω (e ⟨i, j⟩)))
        (fun i q hq => isZero_operationComplex_X_of_notMem (F i)
          (fun j => (Ω (e ⟨i, j⟩)).obj) (fun j => nonzeroDegrees (Ω (e ⟨i, j⟩))) q hq)
        (fun i => isZero_of_notMem_nonzeroDegrees
          (complexOperation (F i) fun j => Ω (e ⟨i, j⟩)))))

end Sigma

/-! ### The operation of a projection -/

section Unit

variable {ι : Type} [Fintype ι] [LinearOrder ι] [Unique ι]
variable {C₀ : Type u} [Category.{v} C₀] [Preadditive C₀]

omit [Fintype ι] in
/-- On a product with one factor, the projection is additive in its slot. -/
theorem isSlotAdditive_eval : IsSlotAdditive (Pi.eval (fun _ : ι => C₀) default) := by
  intro X Y f i g h
  obtain rfl : i = default := Unique.eq_default i
  change Function.update f default (g + h) default =
    Function.update f default g default + Function.update f default h default
  rw [Function.update_self, Function.update_self, Function.update_self]

/-- The summand of the tensor-type complex of the projection, on one complex `K`, that chooses a
given summand of `K`. -/
def unitIndex (K : CochainComplex (Mat_ C₀) ℤ) (S : Finset ℤ) (r : ℤ) (hr : r ∈ S)
    (b : (K.X r).ι) :
    (operationObj (Pi.eval (fun _ : ι => C₀) default) (fun _ => K) (fun _ => S) r).ι :=
  ⟨fun _ => ⟨⟨r, hr⟩, b⟩, by rw [Fintype.sum_unique]⟩

/-- The summands of the tensor-type complex of the projection in a degree of the set of degrees
correspond bijectively to the summands of the complex. -/
theorem unitIndex_bijective (K : CochainComplex (Mat_ C₀) ℤ) (S : Finset ℤ) (r : ℤ)
    (hr : r ∈ S) : Function.Bijective (unitIndex (ι := ι) K S r hr) := by
  constructor
  · intro b b' h
    have h1 := congrFun (congrArg Subtype.val h) default
    exact eq_of_heq (Sigma.mk.inj h1).2
  · intro x
    have hx := x.2
    rw [Fintype.sum_unique] at hx
    rcases hxd : x.1 default with ⟨⟨p, hp⟩, b⟩
    rw [hxd] at hx
    obtain rfl : p = r := hx
    refine ⟨b, Subtype.ext (funext fun i => ?_)⟩
    rw [Unique.eq_default i, hxd]
    rfl

/-- **The operation of a projection is the identity**: on a product with one factor, the
tensor-type complex that the projection induces on a complex `K` is isomorphic to `K`. -/
noncomputable def operationComplexUnitIso (K : CochainComplex (Mat_ C₀) ℤ) (S : Finset ℤ)
    (hS : ∀ q, q ∉ S → Limits.IsZero (K.X q)) :
    K ≅ operationComplex (Pi.eval (fun _ : ι => C₀) default) (fun _ => K) (fun _ => S) :=
  complexIsoOfEquivOn (K := K)
    (L := operationComplex (Pi.eval (fun _ : ι => C₀) default) (fun _ => K) (fun _ => S))
    (fun r => r ∈ S) hS
    (fun r hr => isZero_operationComplex_X_of_notMem _ _ _ r fun hmem => by
      obtain ⟨w, -, hw⟩ := Finset.mem_image.1 hmem
      rw [Fintype.sum_unique] at hw
      exact hr (hw ▸ (w default).1.2))
    (fun r hr => Equiv.ofBijective (unitIndex K S r hr) (unitIndex_bijective K S r hr))
    (fun r hr b => Iso.refl ((K.X r).X b))
    (by
      intro r hr hr' b b'
      have hL := operationComplex_d_apply isSlotAdditive_eval (fun _ : ι => K) (fun _ => S) r
        (r + 1) (unitIndex K S r hr b) (unitIndex K S (r + 1) hr' b')
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      refine Eq.trans ?_ hL.symm
      unfold operationEntry
      rw [Fintype.sum_unique]
      have hsign : operationSign (fun l : ι => (((unitIndex (ι := ι) K S r hr b).1 l).1 : ℤ))
          default = 1 := by
        unfold operationSign
        rw [Finset.filter_false_of_mem (fun l _ => by
          rw [Unique.eq_default l]
          exact lt_irrefl _), Finset.sum_empty]
        rfl
      rw [hsign, one_smul]
      exact (if_pos rfl).symm)

/-- **The operation of a projection is the identity** on formal complexes. -/
noncomputable def complexOperationUnitIso (K : Kom (Mat_ C₀)) :
    complexOperation (Pi.eval (fun _ : ι => C₀) default) (fun _ => K) ≅ K :=
  ObjectProperty.isoMk _ (operationComplexUnitIso K.obj (nonzeroDegrees K)
    (isZero_of_notMem_nonzeroDegrees K)).symm

end Unit

/-! ### Relisting the slots -/

section Reslot

variable {ι ι' : Type} [Fintype ι] [LinearOrder ι] [Fintype ι'] [LinearOrder ι']
variable {C : ι → Type u} [∀ a, Category.{v} (C a)] [∀ a, Preadditive (C a)]
variable {E : Type u'} [Category.{v'} E] [Preadditive E]

/-- A functor `H` on a product of categories whose factors are listed along a bijection `f` of
the slots, as a functor on the product over the original slots: a family is first relisted
along `f`. -/
def slotComp (f : ι' ≃ ι) (H : (∀ c, C (f c)) ⥤ E) : (∀ a, C a) ⥤ E :=
  sigmaComp ((Equiv.sigmaPUnit ι').trans f) (fun c => Pi.eval (fun _ : PUnit => C (f c)) default) H

omit [Fintype ι] [LinearOrder ι] [Fintype ι'] [LinearOrder ι'] [∀ a, Preadditive (C a)]
  [Preadditive E] in
/-- The value of a relisted functor at a family of objects. -/
theorem slotComp_obj (f : ι' ≃ ι) (H : (∀ c, C (f c)) ⥤ E) (X : ∀ a, C a) :
    (slotComp f H).obj X = H.obj fun c => X (f c) :=
  rfl

omit [Fintype ι] [LinearOrder ι] [Fintype ι'] [LinearOrder ι'] [∀ a, Preadditive (C a)]
  [Preadditive E] in
/-- The value of a relisted functor at a family of morphisms. -/
theorem slotComp_map (f : ι' ≃ ι) (H : (∀ c, C (f c)) ⥤ E) {X Y : ∀ a, C a}
    (g : ∀ a, X a ⟶ Y a) :
    (slotComp f H).map (g : X ⟶ Y) =
      H.map ((fun c => g (f c) : ∀ c, X (f c) ⟶ Y (f c)) :
        (fun c => X (f c)) ⟶ (fun c => Y (f c))) :=
  rfl

omit [Fintype ι] [Fintype ι'] in
/-- A relisted functor is additive in each slot when the functor is. -/
theorem isSlotAdditive_slotComp (f : ι' ≃ ι) {H : (∀ c, C (f c)) ⥤ E} (hH : IsSlotAdditive H) :
    IsSlotAdditive (slotComp f H) :=
  isSlotAdditive_sigmaComp _ (fun _ => isSlotAdditive_eval) hH

/-- **Relisting the slots in the same order does not change the operation on complexes**: for
an order-preserving bijection `f` of the slots, the operation of the relisted functor on a
family of formal complexes is the operation of the functor on the relisted family. -/
noncomputable def complexOperationSlotIso (f : ι' ≃ ι) (hf : ∀ c c', c < c' → f c < f c')
    {H : (∀ c, C (f c)) ⥤ E} (hH : IsSlotAdditive H) (Ω : ∀ a, Kom (Mat_ (C a))) :
    complexOperation (slotComp f H) Ω ≅ complexOperation H (fun c => Ω (f c)) :=
  (complexOperationSigmaIso ((Equiv.sigmaPUnit ι').trans f)
      (fun c c' _ _ h => hf c c' h)
      (fun _ j j' h => absurd (Subsingleton.elim j j' ▸ h) (lt_irrefl j'))
      (fun _ => isSlotAdditive_eval) hH Ω).trans
    (complexOperationIso hH fun c => complexOperationUnitIso (Ω (f c)))

end Reslot

end BarNatan

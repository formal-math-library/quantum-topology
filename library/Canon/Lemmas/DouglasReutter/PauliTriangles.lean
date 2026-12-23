import Canon.Lemmas.DouglasReutter.PauliSkeleton
import Canon.Lemmas.Triangulation.SimplexBoundaryTwo

/-!
# State sums with triangles in a 2-category with simple 1-morphisms of dimension two

In the 2-category of words with two Pauli involutions the simple 1-morphisms between objects of
different classes in one component have dimension `2`.  So the weights of the triangles matter
in its state sums: the sum over the states of the boundary of the tetrahedron of the weights of
the edges and of the triangles is `41 / 256 · |G| ^ (-2)`.

## Main results

* `DouglasReutter.finsum_isIn_eq_sum`: a sum over states as a sum over labellings of the edges.
* `GradedWords.Pauli.dim_hom_eq`: the dimension of a 1-morphism.
* `GradedWords.Pauli.finsum_isIn_classSkeleton`: the sum over the states of the weights of the
  edges and of the triangles.
* `GradedWords.Pauli.finsum_isIn_classSkeleton_simplexBoundaryB`: its value for the boundary of the
  tetrahedron.
-/

open CategoryTheory Bicategory Limits PreAbstractSimplicialComplex

namespace DouglasReutter

universe w v u u₁

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {V : Type u₁} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- The sum over the states with values in a skeleton of the weights of the edges and of the
triangles is a sum over the labellings of the edges: every triangle then contributes the sum of
the weights of the 1-morphisms of the skeleton between its edges. -/
theorem finsum_isIn_eq_sum {R : Type*} [CommSemiring R] [Fintype K.OrdEdge]
    [DecidableEq K.OrdEdge] [Fintype K.OrdTriangle] (ω : Skeleton M) [Fintype ω.obj]
    (hω : ∀ A X Y, (ω.hom A X Y).Finite) (u : {A : B // IsSimple A} → R)
    (d : ∀ {A X : B}, (A ⟶ X) → R) :
    ∑ᶠ Γ : {Γ : State M K // Γ.IsIn ω},
        (∏ᶠ a : K.OrdEdge, u ⟨Γ.1.obj a, Γ.1.isSimple_obj a⟩) *
          ∏ᶠ t : K.OrdTriangle, d (Γ.1.hom t) =
      ∑ g : K.OrdEdge → ω.obj, (∏ a, u ⟨(g a).1, ω.isSimple_of_mem (g a).2⟩) *
        ∏ t : K.OrdTriangle,
          ∑ᶠ f : ω.hom (g t.edge2).1 (g t.edge0).1 (g t.edge1).1, d f.1 := by
  classical
  have (A X Y : B) : Fintype (ω.hom A X Y) := (hω A X Y).fintype
  let e : (Σ g : K.OrdEdge → ω.obj, ∀ t : K.OrdTriangle,
      ω.hom (g t.edge2).1 (g t.edge0).1 (g t.edge1).1) ≃ {Γ : State M K // Γ.IsIn ω} :=
    { toFun := fun p => ⟨⟨fun a => (p.1 a).1, fun t => (p.2 t).1,
        fun a => ω.isSimple_of_mem (p.1 a).2, fun t => ω.simple_of_mem (p.2 t).2⟩,
        fun a => (p.1 a).2, fun t => (p.2 t).2⟩
      invFun := fun Γ => ⟨fun a => ⟨Γ.1.obj a, Γ.2.1 a⟩, fun t => ⟨Γ.1.hom t, Γ.2.2 t⟩⟩
      left_inv := fun p => rfl
      right_inv := fun Γ => rfl }
  rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => by
    rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
    rfl

end DouglasReutter

/-- A set of simple objects with one member in each class of simple objects is indexed by any
standard family. -/
theorem CategoryTheory.IsStandardFamily.exists_equiv {k : Type*} [Field k] {C : Type*}
    [Category C] [Preadditive C] [Linear k C] {ι : Type*} {S : ι → C} (hS : IsStandardFamily k S)
    {H : Set C} (hH : ∀ f ∈ H, Simple f)
    (huniq : ∀ f : C, Simple f → ∃! g, g ∈ H ∧ Nonempty (f ≅ g)) :
    ∃ e : ι ≃ H, ∀ i, Nonempty (S i ≅ (e i).1) := by
  choose F hF using fun i => (huniq (S i) (hS.simple i)).exists
  refine ⟨Equiv.ofBijective (fun i => ⟨F i, (hF i).1⟩) ⟨fun i j hij => ?_, fun f => ?_⟩,
    fun i => (hF i).2⟩
  · exact hS.eq_of_iso ((hF i).2.some ≪≫ eqToIso (congrArg Subtype.val hij) ≪≫
      (hF j).2.some.symm)
  · have := hH f.1 f.2
    obtain ⟨i, ⟨e⟩⟩ := hS.exists_iso_of_simple f.1
    exact ⟨i, Subtype.ext ((huniq f.1 this).unique ⟨(hF i).1, ⟨e ≪≫ (hF i).2.some⟩⟩
      ⟨f.2, ⟨Iso.refl _⟩⟩)⟩

namespace GradedWords

universe u v

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]

/-- Isomorphic words have the same number of multi-indices. -/
theorem card_Ix_congr {l l' : Word G k} (e : l ≅ l') :
    ((Ix l.letters).card : k) = ((Ix l'.letters).card : k) := by
  rw [← trace_id, ← trace_id, ← e.hom_inv_id, trace_comp_comm, e.inv_hom_id]

/-- A biproduct of two words has the multi-indices of both. -/
theorem card_Ix_biprod (l l' : Word G k) [HasBinaryBiproduct l l'] :
    ((Ix (l ⊞ l').letters).card : k) =
      ((Ix l.letters).card : k) + ((Ix l'.letters).card : k) := by
  rw [← trace_id, ← trace_id, ← trace_id, ← biprod.total, trace_add, trace_comp_comm,
    trace_comp_comm biprod.snd, biprod.inl_fst, biprod.inr_snd]

namespace Pauli

variable [CharZero k]

section Dim

variable [Finite G] [IsAlgClosed k] (b : Bichar G k) (χ : AddChar (ZMod 8 × ZMod 2) k)

/-- The dimension of a 1-morphism is the number of the multi-indices of its word, times the square
of a value of the character. -/
theorem dim_hom_eq {A X : Pauli G k} (f : A ⟶ X) :
    (isPrefusion b).dim (pivotal b χ) f =
      χ (A.as + X.as) ^ 2 * ((Ix (letters f)).card : k) := by
  change (isPrefusion b).endUnitEquiv ((pivotal b χ).backTrace (𝟙 f)) = _
  have h : (pivotal b χ).backTrace (𝟙 f) = (χ (A.as + X.as) ^ 2 * ((Ix (letters f)).card : k)) •
      𝟙 (𝟙 (semistrict b).tensorUnit) := by
    apply hom₂_ext_row
    intro p hp
    obtain rfl : p = [] := mem_Ix_nil.1 hp
    rw [mat_backTrace, mat_smul, Pi.smul_apply, sq,
      show ∑ p ∈ Ix (letters f), mat (𝟙 f) p p = ((Ix (letters f)).card : k) from trace_id f.X]
    congr 1
    rw [mat_id, letters_id]
    funext q
    simp [idMat, Pi.single_apply, eq_comm, mem_Ix_nil]
  rw [h]
  refine (map_smul (isPrefusion b).endUnitEquiv _ (1 : End _)).trans ?_
  rw [map_one, smul_eq_mul, mul_one]

end Dim

/-- The weight of a triangle: half the sum of the dimensions of the simple 1-morphisms of one
degree between its edges, by the difference of their classes. -/
def triangleWeight (x : ZMod 2 × ZMod 2) : ℕ :=
  if x.2 = 0 then (if x.1 = 0 then 4 else 2) else 0

/-- The scalar of the 1-morphisms between chosen objects. -/
theorem signInt_rep_sub : ∀ p q r : ZMod 2 × ZMod 2,
    signInt (((r.1.val : ZMod 8), r.2) - (((p.1.val : ZMod 8), p.2) + ((q.1.val : ZMod 8), q.2))) =
      if (r - (p + q)).2 = 0 then (if (r - (p + q)).1 = 0 then 1 else -1) else 0 := by
  decide

/-- The simple 1-morphisms between two objects: a standard family in which the numbers of
multi-indices add up to the order of the group times `4`, `2` or `0`. -/
theorem exists_isStandardFamily_card [Fintype G] (c : k) (x : ZMod 2 × ZMod 2)
    (hc : c = ((if x.2 = 0 then (if x.1 = 0 then 1 else -1) else 0 : ℤ) : k)) :
    ∃ (ι : Type u) (_ : Fintype ι) (S : ι → InvolutionPair (Word G k) c), IsStandardFamily k S ∧
      ∑ i, ((Ix (S i).X.letters).card : k) = (triangleWeight x : k) * (Fintype.card G : k) := by
  have hl : ∀ g : G, ((Ix (GradedWords.line g : Word G k).letters).card : k) = 1 := fun g => by
    rw [Ix_line, Finset.card_singleton, Nat.cast_one]
  by_cases h2 : x.2 = 0
  · by_cases h1 : x.1 = 0
    · obtain rfl : c = 1 := by rw [hc, if_pos h2, if_pos h1, Int.cast_one]
      refine ⟨G × Bool × Bool, inferInstance, _,
        InvolutionPair.isStandardFamily_line isStandardFamily_lineWord two_ne_zero, ?_⟩
      simp only [hl, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_bool, nsmul_eq_mul, mul_one, triangleWeight, if_pos h2, if_pos h1]
      push_cast
      ring
    · obtain rfl : c = -1 := by rw [hc, if_pos h2, if_neg h1, Int.cast_neg, Int.cast_one]
      have : HasBinaryBiproducts (Word G k) := hasBinaryBiproducts_of_finite_biproducts _
      refine ⟨G, inferInstance, _,
        InvolutionPair.isStandardFamily_double isStandardFamily_lineWord two_ne_zero, ?_⟩
      simp only [card_Ix_biprod, hl, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, triangleWeight, if_pos h2, if_neg h1]
      push_cast
      ring
  · obtain rfl : c = 0 := by rw [hc, if_neg h2, Int.cast_zero]
    refine ⟨PEmpty.{u + 1}, inferInstance, _, InvolutionPair.isStandardFamily_zero, ?_⟩
    simp [triangleWeight, if_neg h2]

variable [Fintype G] [IsAlgClosed k] (b : Bichar G k)

/-- The simple 1-morphisms of the skeleton between chosen objects are finitely many, and their
dimensions add up to the order of the group times `4` for equal classes, `2` for different classes
of one component, and `0`. -/
theorem finite_hom_and_finsum_dim (p q r : ZMod 2 × ZMod 2) :
    ((classSkeleton b).hom (rep G k p) (rep G k q) (rep G k r)).Finite ∧
      ∑ᶠ f : (classSkeleton b).hom (rep G k p) (rep G k q) (rep G k r),
          (isPrefusion b).dim (pivotal b (1 : AddChar (ZMod 8 × ZMod 2) k)) f.1 =
        (triangleWeight (r - (p + q)) : k) * (Fintype.card G : k) := by
  obtain ⟨ι, _, S, hS, hsum⟩ := exists_isStandardFamily_card (G := G)
    (sign k ((rep G k r).as - ((rep G k p).as + (rep G k q).as))) (r - (p + q))
    (congrArg Int.cast (signInt_rep_sub p q r))
  have hmem : ∀ s, rep G k s ∈ (classSkeleton b).obj := fun s => Set.mem_range_self s
  have hd (f : (semistrict b).tensorObj (rep G k p) (rep G k q) ⟶ rep G k r) :
      (isPrefusion b).dim (pivotal b (1 : AddChar (ZMod 8 × ZMod 2) k)) f =
        ((Ix f.X.letters).card : k) :=
    (dim_hom_eq b 1 f).trans (by rw [AddChar.one_apply, one_pow, one_mul]; rfl)
  obtain ⟨e, he⟩ := hS.exists_equiv (fun f hf => (classSkeleton b).simple_of_mem hf)
    fun f hf => (classSkeleton b).existsUnique_hom f (hmem p) (hmem q) (hmem r) hf
  refine ⟨Finite.of_equiv ι e, (finsum_comp_equiv e (f := fun f : (classSkeleton b).hom _ _ _ =>
    (isPrefusion b).dim (pivotal b 1) f.1)).symm.trans ?_⟩
  rw [← hsum, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun i _ => (hd _).trans ?_
  obtain ⟨α⟩ := he i
  exact (card_Ix_congr ⟨InvolutionPair.Hom.hom α.hom, InvolutionPair.Hom.hom α.inv,
    congrArg InvolutionPair.Hom.hom α.hom_inv_id,
    congrArg InvolutionPair.Hom.hom α.inv_hom_id⟩).symm

/-- For the trivial character the sum over the states of the weights of the edges and of the
triangles, by the labellings of the edges with classes. -/
theorem finsum_isIn_classSkeleton {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
    [Fintype K.OrdEdge] [DecidableEq K.OrdEdge] [Fintype K.OrdTriangle] :
    ∑ᶠ Γ : {Γ : DouglasReutter.State (semistrict b) K // Γ.IsIn (classSkeleton b)},
        (∏ᶠ a : K.OrdEdge, ((isPrefusion b).simpleDim (pivotal b 1)
          ⟨Γ.1.obj a, Γ.1.isSimple_obj a⟩)⁻¹) *
          ∏ᶠ t : K.OrdTriangle, (isPrefusion b).dim (pivotal b 1) (Γ.1.hom t) =
      ((8 * (Fintype.card G : k))⁻¹) ^ Fintype.card K.OrdEdge *
        (Fintype.card G : k) ^ Fintype.card K.OrdTriangle *
          ((∑ g : K.OrdEdge → ZMod 2 × ZMod 2, ∏ t : K.OrdTriangle,
            triangleWeight (g t.edge1 - (g t.edge2 + g t.edge0)) : ℕ) : k) := by
  classical
  let e := classSkeletonObjEquiv b
  let _ := Fintype.ofEquiv _ e
  rw [DouglasReutter.finsum_isIn_eq_sum (classSkeleton b) ?_
    (fun A => ((isPrefusion b).simpleDim (pivotal b 1) A)⁻¹)
    fun f => (isPrefusion b).dim (pivotal b 1) f]
  · rw [← Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl _) e), Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Nat.cast_prod, mul_assoc]
    congr 1
    · rw [Finset.prod_congr rfl fun a _ => by
        rw [simpleDim_eq, AddChar.one_apply, one_pow, one_mul], Finset.prod_const,
        Finset.card_univ]
    · rw [← Finset.card_univ (α := K.OrdTriangle), ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun t _ =>
        (finite_hom_and_finsum_dim b (g t.edge2) (g t.edge0) (g t.edge1)).2.trans (mul_comm _ _)
  · intro A X Y
    rcases ((classSkeleton b).hom A X Y).eq_empty_or_nonempty with h | ⟨f, hf⟩
    · rw [h]
      exact Set.finite_empty
    · obtain ⟨⟨p, rfl⟩, ⟨q, rfl⟩, ⟨r, rfl⟩⟩ := (classSkeleton b).mem_obj_of_mem_hom hf
      exact (finite_hom_and_finsum_dim b p q r).1

/-- The sum of the products of the weights of the triangles over the labellings of the edges of
the boundary of the tetrahedron. -/
theorem sum_prod_triangleWeight : ∑ g : {p : Fin 4 × Fin 4 // p.1 < p.2} → ZMod 2 × ZMod 2,
    ∏ t : {p : Fin 4 × Fin 4 × Fin 4 // p.1 < p.2.1 ∧ p.2.1 < p.2.2},
      triangleWeight (g ⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩ -
        (g ⟨(t.1.1, t.1.2.1), t.2.1⟩ + g ⟨t.1.2, t.2.2⟩)) = 41984 := by
  decide +kernel

/-- For the trivial character the sum over the states of the boundary of the tetrahedron of the
weights of the edges and of the triangles is `41 / 256 · |G| ^ (-2)`. -/
theorem finsum_isIn_classSkeleton_simplexBoundaryB :
    ∑ᶠ Γ : {Γ : DouglasReutter.State (semistrict b)
          (TriangulationB.simplexBoundaryB 2).complex.toPreAbstractSimplicialComplex //
          Γ.IsIn (classSkeleton b)},
        (∏ᶠ a, ((isPrefusion b).simpleDim (pivotal b 1) ⟨Γ.1.obj a, Γ.1.isSimple_obj a⟩)⁻¹) *
          ∏ᶠ t, (isPrefusion b).dim (pivotal b 1) (Γ.1.hom t) =
      41 / 256 * ((Fintype.card G : k) ^ 2)⁻¹ := by
  classical
  have hne {s : Finset (Fin 4)} (hs : s.card ≤ 3) : s ≠ Finset.univ := fun h => by
    rw [h, Finset.card_univ, Fintype.card_fin] at hs
    omega
  let eE : {p : Fin 4 × Fin 4 // p.1 < p.2} ≃
      (TriangulationB.simplexBoundaryB 2).complex.toPreAbstractSimplicialComplex.OrdEdge :=
    { toFun := fun p => ⟨p.1, p.2, Finset.insert_nonempty _ _,
        hne (Finset.card_le_two.trans (by norm_num))⟩
      invFun := fun e => ⟨e.1, e.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eT : {p : Fin 4 × Fin 4 × Fin 4 // p.1 < p.2.1 ∧ p.2.1 < p.2.2} ≃
      (TriangulationB.simplexBoundaryB 2).complex.toPreAbstractSimplicialComplex.OrdTriangle :=
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2, Finset.insert_nonempty _ _, hne Finset.card_le_three⟩
      invFun := fun t => ⟨t.1, t.2.1, t.2.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let _ := Fintype.ofEquiv _ eE
  let _ := Fintype.ofEquiv _ eT
  have hsum : ∑ g : OrdEdge
        (TriangulationB.simplexBoundaryB 2).complex.toPreAbstractSimplicialComplex →
        ZMod 2 × ZMod 2, ∏ t : OrdTriangle _,
        triangleWeight (g t.edge1 - (g t.edge2 + g t.edge0)) = 41984 := by
    rw [← sum_prod_triangleWeight, ← Equiv.sum_comp (Equiv.arrowCongr eE (Equiv.refl _))]
    exact Finset.sum_congr rfl fun g _ => (Equiv.prod_comp eT _).symm
  have hG : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [finsum_isIn_classSkeleton, hsum,
    (Fintype.card_congr eE.symm).trans (show Fintype.card {p : Fin 4 × Fin 4 // p.1 < p.2} = 6 by
      decide),
    (Fintype.card_congr eT.symm).trans (show Fintype.card
      {p : Fin 4 × Fin 4 × Fin 4 // p.1 < p.2.1 ∧ p.2.1 < p.2.2} = 4 by decide)]
  push_cast
  field_simp
  norm_num

end Pauli

end GradedWords

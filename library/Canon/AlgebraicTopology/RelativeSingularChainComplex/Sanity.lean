/-
Tests for the relative singular chain complex.
-/
import Canon.AlgebraicTopology.RelativeSingularChainComplex
import Canon.AlgebraicTopology.RelativeHomology
import Canon.AlgebraicTopology.SingularChainComplex.Sanity
import Canon.Lemmas.SingularHomology.CellAttachment
import Canon.Lemmas.SingularHomology.CycleClass
import Canon.Lemmas.SingularHomology.PairBoundary
import Canon.Lemmas.SingularHomology.PairTools
import Canon.Lemmas.SingularHomology.RelativeFunctor

/-!
# Tests for `AlgebraicTopology.relativeSingularChainComplex`

* The chains of the subspace, the chains of the space and the relative chains form a short exact
  sequence of chain complexes, and of modules in every degree (`shortExact_complexes`,
  `exact_chains`).
* The relative chains of degree `n` are free: the classes of the singular simplices that do not
  lie in the subspace are a basis (`exists_basis`); the class of a simplex lying in the subspace
  is zero, the class of any other simplex is not (`simplexClass_eq_zero_of_forall_mem`,
  `simplexClass_ne_zero`).
* The boundary of the class of a simplex is the alternating sum of the classes of its faces
  (`d_simplexClass`).
* The standard simplex modulo its boundary: the identity simplex is a relative cycle, its class is
  not zero, and for the `1`-simplex it is not a cycle of the simplex itself
  (`d_simplexClass_identity`, `simplexClass_identity_ne_zero`, `d_ofSimplex_identity_ne_zero`).
* The boundary of the standard simplex modulo the union `Λ` of all its faces but one: the
  boundary of the identity simplex, which is a chain of the boundary of the simplex, is the
  remaining face up to sign; the class of that face is not zero, and it is a relative cycle
  (`inclusionChainMap_sum_boundaryFace`, `simplexClass_sum_boundaryFace`,
  `simplexClass_boundaryFace_ne_zero`, `d_simplexClass_boundaryFace`).
* Modulo the whole space the complex is zero (`isZero_self`); modulo the empty set it is the
  singular chain complex (`isIso_quotientMap_empty`).
* A point modulo the empty set: every module of chains is free of rank one, the boundary of the
  simplex of dimension `1` is zero and that of the simplex of dimension `2` is the simplex of
  dimension `1` (`nonempty_point_linearEquiv`, `d_point_one`, `d_point_two`).
* The homology of the complex is relative singular homology (`homology_eq_relativeHomology`); for
  the unit interval modulo its end points it is free of rank one in degree `1`
  (`nonempty_homology_Icc_endpoints_linearEquiv`).
-/

namespace AlgebraicTopology.RelativeSingularChainComplexSanity

open CategoryTheory Limits

universe u v

section General

variable (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X] (A B : Set X) (h : B ⊆ A)

/-- The quotient chain map `S_*(A; R) → S_*(A, B; R)`. -/
noncomputable def quotientMap :
    singularChainComplexB R A ⟶ relativeSingularChainComplex R A B h :=
  toRelativeChainComplex R A B h

/-- The class in `S_n(A, B; R)` of a singular `n`-simplex of `A`. -/
noncomputable def simplexClass (n : ℕ) (s : C(stdSimplex ℝ (Fin (n + 1)), A)) :
    (relativeSingularChainComplex R A B h).X n :=
  ((quotientMap R A B h).f n).hom (singularChainComplexB.ofSimplex R n s)

/-- The homology of the relative singular chain complex is relative singular homology. -/
theorem homology_eq_relativeHomology (n : ℕ) :
    (relativeSingularChainComplex R A B h).homology n = relativeHomology R A B h n :=
  rfl

/-- The sequence `0 → S_*(B; R) → S_*(A; R) → S_*(A, B; R) → 0` of chain complexes is short
exact. -/
theorem shortExact_complexes :
    ∃ w, (ShortComplex.mk (inclusionChainMap R A B h) (quotientMap R A B h) w).ShortExact :=
  ⟨cokernel.condition _, pairShortComplex_shortExact R A B h⟩

/-- In every degree `0 → S_n(B; R) → S_n(A; R) → S_n(A, B; R) → 0` is an exact sequence of
modules: the chains of `B` embed in the chains of `A`, the relative chains are a quotient of the
chains of `A`, and the chains that become zero are those of `B`. -/
theorem exact_chains (n : ℕ) :
    Function.Injective ((inclusionChainMap R A B h).f n).hom ∧
      LinearMap.range ((inclusionChainMap R A B h).f n).hom =
        LinearMap.ker ((quotientMap R A B h).f n).hom ∧
      Function.Surjective ((quotientMap R A B h).f n).hom :=
  have hS := (pairShortComplex_shortExact R A B h).map_of_exact (HomologicalComplex.eval _ _ n)
  ⟨hS.moduleCat_injective_f, hS.exact.moduleCat_range_eq_ker, hS.moduleCat_surjective_g⟩

/-- The relative chains of degree `n` are a free module: the classes of the singular
`n`-simplices of `A` whose image does not lie in `B` are a basis. -/
theorem exists_basis (n : ℕ) :
    ∃ b : Module.Basis {s : C(stdSimplex ℝ (Fin (n + 1)), A) // ¬ ∀ x, (s x : X) ∈ B} R
        ((relativeSingularChainComplex R A B h).X n),
      ∀ s, b s = simplexClass R A B h n s.1 :=
  relativeChainComplex.exists_basis R A B h n

/-- The class of a singular simplex lying in `B` is zero. -/
theorem simplexClass_eq_zero_of_forall_mem (n : ℕ) (s : C(stdSimplex ℝ (Fin (n + 1)), A))
    (hs : ∀ x, (s x : X) ∈ B) : simplexClass R A B h n s = 0 := by
  have h1 := inclusionChainMap_ofSimplex R A B h n
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)).comp s) hs
  have h2 : corestrict ((⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)).comp s) A
      (fun x => h (hs x)) = s := rfl
  rw [h2] at h1
  unfold simplexClass
  rw [← h1]
  exact toRelativeChainComplex_inclusionChainMap_apply R A B h n _

/-- Fails to vanish.  Over a nontrivial ring the class of a singular simplex that does not lie
in `B` is not zero. -/
theorem simplexClass_ne_zero [Nontrivial R] (n : ℕ) (s : C(stdSimplex ℝ (Fin (n + 1)), A))
    (hs : ¬ ∀ x, (s x : X) ∈ B) : simplexClass R A B h n s ≠ 0 := by
  obtain ⟨b, hb⟩ := exists_basis R A B h n
  rw [← hb ⟨s, hs⟩]
  exact b.ne_zero _

/-- The boundary of the class of a singular simplex is the alternating sum of the classes of its
faces. -/
theorem d_simplexClass (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 2)), A)) :
    ((relativeSingularChainComplex R A B h).d (n + 1) n).hom (simplexClass R A B h (n + 1) σ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • simplexClass R A B h n (σ.comp (stdFace i)) := by
  have hc := congrArg (fun f => f.hom (singularChainComplexB.ofSimplex R (n + 1) σ))
    ((quotientMap R A B h).comm (n + 1) n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
  unfold simplexClass
  rw [hc, singularChainComplexB.d_ofSimplex, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_zsmul _ _ _

/-- Modulo the whole space the relative singular chain complex is zero. -/
theorem isZero_self : IsZero (relativeSingularChainComplex R A A le_rfl) := by
  have h1 : inclusionChainMap R A A (le_refl A) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
  have : Epi (inclusionChainMap R A A (le_refl A)) := by rw [h1]; infer_instance
  exact isZero_cokernel_of_epi _

/-- Modulo the empty set the relative singular chain complex is the singular chain complex: the
quotient map is an isomorphism. -/
theorem isIso_quotientMap_empty : IsIso (quotientMap R A ∅ (Set.empty_subset A)) :=
  HomologicalComplex.isIso_cokernel_π_of_isZero_X _ fun i =>
    isZero_singularChainComplexFunctor_X_of_isEmpty _ (TopCat.of (∅ : Set X)) i

end General

section Simplex

variable (R : Type v) [CommRing R]

/-- The boundary of the standard `n`-simplex: its points with a vanishing coordinate. -/
def simplexBoundary (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {x | x ∈ stdSimplex ℝ (Fin (n + 1)) ∧ ∃ i, x i = 0}

/-- The boundary of the standard simplex lies in the simplex. -/
theorem simplexBoundary_subset (n : ℕ) : simplexBoundary n ⊆ stdSimplex ℝ (Fin (n + 1)) :=
  fun _ hx => hx.1

/-- Example.  In the relative singular chain complex of the standard simplex modulo its boundary
the identity singular simplex is a relative cycle: the boundary of its class is zero. -/
theorem d_simplexClass_identity (n : ℕ) :
    ((relativeSingularChainComplex R (stdSimplex ℝ (Fin (n + 2))) (simplexBoundary (n + 1))
        (simplexBoundary_subset (n + 1))).d (n + 1) n).hom
      (simplexClass R (stdSimplex ℝ (Fin (n + 2))) (simplexBoundary (n + 1))
        (simplexBoundary_subset (n + 1)) (n + 1) (ContinuousMap.id _)) = 0 := by
  have hc := isCycle_toRelativeChainComplex_ofSimplex_of_boundary R
    (simplexBoundary_subset (n + 1)) (n + 1)
    (⟨Subtype.val, continuous_subtype_val⟩ : C(stdSimplex ℝ (Fin (n + 2)), Fin (n + 2) → ℝ))
    (fun x => x.2) (fun x hx => ⟨x.2, hx⟩)
  exact (isCycle_succ_iff R n _).1 hc

/-- The class of the identity singular simplex of the standard simplex modulo its boundary is not
zero, over a nontrivial ring. -/
theorem simplexClass_identity_ne_zero [Nontrivial R] (n : ℕ) :
    simplexClass R (stdSimplex ℝ (Fin (n + 1))) (simplexBoundary n) (simplexBoundary_subset n) n
      (ContinuousMap.id _) ≠ 0 := by
  refine simplexClass_ne_zero R _ _ _ n _ fun hall => ?_
  have hmem : (fun _ : Fin (n + 1) => ((n : ℝ) + 1)⁻¹) ∈ stdSimplex ℝ (Fin (n + 1)) := by
    refine ⟨fun _ => by positivity, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  obtain ⟨-, i, hi⟩ := hall ⟨_, hmem⟩
  have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  exact hpos.ne' hi

/-- Fails to be a cycle.  In the singular chain complex of the standard `1`-simplex itself the
identity singular simplex is not a cycle, over a nontrivial ring: it is a cycle only modulo the
boundary. -/
theorem d_ofSimplex_identity_ne_zero [Nontrivial R] :
    ((singularChainComplexB R (stdSimplex ℝ (Fin 2))).d 1 0).hom
      (singularChainComplexB.ofSimplex R 1 (ContinuousMap.id _)) ≠ 0 := by
  classical
  intro h0
  rw [singularChainComplexB.d_ofSimplex] at h0
  have h1 := congrArg (singularChainComplexB.coeff R 0 (stdFace (0 : Fin 2))) h0
  have hne : (stdFace (1 : Fin 2) : C(stdSimplex ℝ (Fin 1), stdSimplex ℝ (Fin 2))) ≠
      stdFace (0 : Fin 2) := by
    intro he
    have x : stdSimplex ℝ (Fin 1) := ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩
    have e0 : (stdFace (0 : Fin 2) x).1 0 = 0 := stdFace_apply_self 0 x
    have e1 : (stdFace (0 : Fin 2) x).1 1 = 0 := by
      rw [← he]
      exact stdFace_apply_self 1 x
    have hsum : ∑ i, (stdFace (0 : Fin 2) x).1 i = 1 := (stdFace (0 : Fin 2) x).2.2
    rw [Fin.sum_univ_two, e0, e1] at hsum
    norm_num at hsum
  rw [Fin.sum_univ_two, map_add, map_zsmul, map_zsmul, ContinuousMap.id_comp,
    ContinuousMap.id_comp, singularChainComplexB.coeff_ofSimplex,
    singularChainComplexB.coeff_ofSimplex, if_pos rfl, if_neg hne, map_zero] at h1
  simp at h1

/-- The union of the faces of the standard `n`-simplex other than the `j`-th: its points with a
vanishing coordinate of index other than `j`. -/
def simplexHorn (n : ℕ) (j : Fin (n + 1)) : Set (Fin (n + 1) → ℝ) :=
  {x | x ∈ stdSimplex ℝ (Fin (n + 1)) ∧ ∃ i, i ≠ j ∧ x i = 0}

/-- The union of all faces but one lies in the boundary of the standard simplex. -/
theorem simplexHorn_subset (n : ℕ) (j : Fin (n + 1)) : simplexHorn n j ⊆ simplexBoundary n :=
  fun _ hx => ⟨hx.1, hx.2.choose, hx.2.choose_spec.2⟩

/-- The `i`-th face of the standard `(n + 1)`-simplex, as a singular `n`-simplex of the boundary
of the standard `(n + 1)`-simplex. -/
noncomputable def boundaryFace (n : ℕ) (i : Fin (n + 2)) :
    C(stdSimplex ℝ (Fin (n + 1)), simplexBoundary (n + 1)) :=
  corestrict ((⟨Subtype.val, continuous_subtype_val⟩ :
    C(stdSimplex ℝ (Fin (n + 2)), Fin (n + 2) → ℝ)).comp (stdFace i)) (simplexBoundary (n + 1))
    fun x => ⟨(stdFace i x).2, i, stdFace_apply_self i x⟩

/-- The boundary of the identity singular simplex of the standard `(n + 1)`-simplex is a chain of
the boundary of the simplex: the alternating sum of the faces. -/
theorem inclusionChainMap_sum_boundaryFace (n : ℕ) :
    ((inclusionChainMap R (stdSimplex ℝ (Fin (n + 2))) (simplexBoundary (n + 1))
        (simplexBoundary_subset (n + 1))).f n).hom
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        singularChainComplexB.ofSimplex R n (boundaryFace n i)) =
    ((singularChainComplexB R (stdSimplex ℝ (Fin (n + 2)))).d (n + 1) n).hom
      (singularChainComplexB.ofSimplex R (n + 1) (ContinuousMap.id _)) :=
  inclusionChainMap_sum_faces R _ _ (simplexBoundary_subset (n + 1)) n
    (⟨Subtype.val, continuous_subtype_val⟩ : C(stdSimplex ℝ (Fin (n + 2)), Fin (n + 2) → ℝ))
    (fun x => x.2) fun i x => ⟨(stdFace i x).2, i, stdFace_apply_self i x⟩

/-- Example.  The boundary of the identity simplex of the standard `(n + 1)`-simplex is a chain
`c` of the boundary of the simplex, and in the relative singular chain complex of the boundary of
the simplex modulo the union `Λ` of all its faces but the `j`-th the class of `c` is the `j`-th
face up to the sign `(-1)^j`: the other faces lie in `Λ`. -/
theorem simplexClass_sum_boundaryFace (n : ℕ) (j : Fin (n + 2)) :
    ∃ c : (singularChainComplexB R (simplexBoundary (n + 1))).X n,
      ((inclusionChainMap R (stdSimplex ℝ (Fin (n + 2))) (simplexBoundary (n + 1))
          (simplexBoundary_subset (n + 1))).f n).hom c =
        ((singularChainComplexB R (stdSimplex ℝ (Fin (n + 2)))).d (n + 1) n).hom
          (singularChainComplexB.ofSimplex R (n + 1) (ContinuousMap.id _)) ∧
      ((quotientMap R (simplexBoundary (n + 1)) (simplexHorn (n + 1) j)
          (simplexHorn_subset (n + 1) j)).f n).hom c =
        (-1 : ℤ) ^ (j : ℕ) • simplexClass R (simplexBoundary (n + 1)) (simplexHorn (n + 1) j)
          (simplexHorn_subset (n + 1) j) n (boundaryFace n j) := by
  refine ⟨_, inclusionChainMap_sum_boundaryFace R n, ?_⟩
  rw [map_sum, Finset.sum_eq_single j]
  · exact map_zsmul _ _ _
  · intro i _ hij
    rw [map_zsmul]
    have h0 := simplexClass_eq_zero_of_forall_mem R (simplexBoundary (n + 1))
      (simplexHorn (n + 1) j) (simplexHorn_subset (n + 1) j) n (boundaryFace n i)
      fun x => ⟨(stdFace i x).2, i, hij, stdFace_apply_self i x⟩
    unfold simplexClass at h0
    rw [h0, smul_zero]
  · exact fun hj => absurd (Finset.mem_univ j) hj

/-- The barycentre of the standard simplex. -/
noncomputable def barycentre (n : ℕ) : stdSimplex ℝ (Fin (n + 1)) :=
  ⟨fun _ => ((n : ℝ) + 1)⁻¹, fun _ => by positivity, by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)⟩

/-- In the boundary of the standard simplex modulo the union `Λ` of all its faces but the
`j`-th, the class of the `j`-th face is not zero over a nontrivial ring: the face does not lie
in `Λ`. -/
theorem simplexClass_boundaryFace_ne_zero [Nontrivial R] (n : ℕ) (j : Fin (n + 2)) :
    simplexClass R (simplexBoundary (n + 1)) (simplexHorn (n + 1) j)
      (simplexHorn_subset (n + 1) j) n (boundaryFace n j) ≠ 0 := by
  refine simplexClass_ne_zero R _ _ _ n _ fun hall => ?_
  obtain ⟨-, i, hij, hi⟩ := hall (barycentre n)
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
  have hk : (stdFace j (barycentre n)) (j.succAbove k) = ((n : ℝ) + 1)⁻¹ :=
    stdFace_apply_succAbove j (barycentre n) k
  have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  exact hpos.ne' (hk.symm.trans hi)

/-- In the boundary of the standard simplex modulo the union `Λ` of all its faces but the
`j`-th, the `j`-th face is a relative cycle: its own faces lie in `Λ`. -/
theorem d_simplexClass_boundaryFace (n : ℕ) (j : Fin (n + 3)) :
    ((relativeSingularChainComplex R (simplexBoundary (n + 2)) (simplexHorn (n + 2) j)
        (simplexHorn_subset (n + 2) j)).d (n + 1) n).hom
      (simplexClass R (simplexBoundary (n + 2)) (simplexHorn (n + 2) j)
        (simplexHorn_subset (n + 2) j) (n + 1) (boundaryFace (n + 1) j)) = 0 := by
  rw [d_simplexClass]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [simplexClass_eq_zero_of_forall_mem R _ _ _ n _ fun x => ?_, smul_zero]
  exact ⟨(stdFace j (stdFace k x)).2, j.succAbove k, Fin.succAbove_ne j k, by
    rw [show (((boundaryFace (n + 1) j).comp (stdFace k)) x : Fin (n + 3) → ℝ) =
      (stdFace j (stdFace k x) : Fin (n + 3) → ℝ) from rfl]
    exact (stdFace_apply_succAbove j (stdFace k x) k).trans (stdFace_apply_self k x)⟩

end Simplex

section Point

variable (R : Type v) [CommRing R]

/-- A point modulo the empty set: every module of relative chains is free of rank one. -/
theorem nonempty_point_linearEquiv (n : ℕ) :
    Nonempty ((relativeSingularChainComplex R (Set.univ : Set PUnit.{u + 1}) ∅
      (Set.empty_subset _)).X n ≃ₗ[R] R) := by
  obtain ⟨b, -⟩ := exists_basis R (Set.univ : Set PUnit.{u + 1}) ∅ (Set.empty_subset _) n
  have hx : Nonempty (stdSimplex ℝ (Fin (n + 1))) :=
    ⟨⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩⟩
  have : Unique {s : C(stdSimplex ℝ (Fin (n + 1)), (Set.univ : Set PUnit.{u + 1})) //
      ¬ ∀ x, (s x : PUnit.{u + 1}) ∈ (∅ : Set PUnit.{u + 1})} :=
    { default := ⟨ContinuousMap.const _ ⟨PUnit.unit, trivial⟩, fun hall => hall hx.some⟩
      uniq := fun s => Subtype.ext (ContinuousMap.ext fun x => Subsingleton.elim _ _) }
  exact ⟨b.repr.trans (Finsupp.uniqueLinearEquiv R R default)⟩

/-- A point modulo the empty set: the boundary of the singular simplex of dimension `1` is
zero, the difference of its two faces, which are equal. -/
theorem d_point_one (σ : C(stdSimplex ℝ (Fin 2), (Set.univ : Set PUnit.{u + 1}))) :
    ((relativeSingularChainComplex R (Set.univ : Set PUnit.{u + 1}) ∅
        (Set.empty_subset _)).d 1 0).hom
      (simplexClass R (Set.univ : Set PUnit.{u + 1}) ∅ (Set.empty_subset _) 1 σ) = 0 := by
  rw [d_simplexClass, Fin.sum_univ_two]
  have h1 : σ.comp (stdFace (1 : Fin 2)) = σ.comp (stdFace (0 : Fin 2)) :=
    ContinuousMap.ext fun x => Subsingleton.elim _ _
  rw [h1]
  simp

/-- A point modulo the empty set: the boundary of the singular simplex of dimension `2` is the
singular simplex of dimension `1`, the alternating sum of its three faces, which are equal. -/
theorem d_point_two (σ : C(stdSimplex ℝ (Fin 3), (Set.univ : Set PUnit.{u + 1}))) :
    ((relativeSingularChainComplex R (Set.univ : Set PUnit.{u + 1}) ∅
        (Set.empty_subset _)).d 2 1).hom
      (simplexClass R (Set.univ : Set PUnit.{u + 1}) ∅ (Set.empty_subset _) 2 σ) =
      simplexClass R (Set.univ : Set PUnit.{u + 1}) ∅ (Set.empty_subset _) 1
        (σ.comp (stdFace 0)) := by
  rw [d_simplexClass, Fin.sum_univ_three]
  have h1 : σ.comp (stdFace (1 : Fin 3)) = σ.comp (stdFace (0 : Fin 3)) :=
    ContinuousMap.ext fun x => Subsingleton.elim _ _
  have h2 : σ.comp (stdFace (2 : Fin 3)) = σ.comp (stdFace (0 : Fin 3)) :=
    ContinuousMap.ext fun x => Subsingleton.elim _ _
  rw [h1, h2]
  simp

end Point

section Interval

variable (R : Type v) [CommRing R]

/-- The unit interval modulo its two end points: the homology of the relative singular chain
complex in degree `1` is free of rank one. -/
theorem nonempty_homology_Icc_endpoints_linearEquiv (h : ({0, 1} : Set ℝ) ⊆ Set.Icc 0 1) :
    Nonempty ((relativeSingularChainComplex R (Set.Icc (0 : ℝ) 1) {0, 1} h).homology 1 ≃ₗ[R] R) :=
  RelativeHomologySanity.nonempty_relativeHomology_Icc_endpoints_one_linearEquiv R

end Interval

end AlgebraicTopology.RelativeSingularChainComplexSanity

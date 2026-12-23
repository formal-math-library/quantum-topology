import Canon.AlgebraicTopology.SingularHomology.Cubical

noncomputable section

open CategoryTheory Limits
open scoped unitInterval Topology

namespace CubicalSanity

/-- The cubical singular homology of a point vanishes in every positive degree: every singular
cube of positive dimension in a point is degenerate.
Catalogue: ht-con-cubical-singular-homology. -/
theorem homology_punit_succ (n : ℕ) : IsZero (CubicalSingular.homology ℤ PUnit.{1} (n + 1)) := by
  have htop : CubicalSingular.degenerateSubmodule ℤ PUnit.{1} (n + 1) = ⊤ := by
    refine eq_top_iff.mpr fun c _ => ?_
    rw [CubicalSingular.degenerateSubmodule, Finsupp.mem_supported]
    intro T _
    exact ⟨0, fun _ _ _ => Subsingleton.elim _ _⟩
  have hX : Subsingleton ((CubicalSingular.chainComplex ℤ PUnit.{1}).X (n + 1)) := by
    change Subsingleton ((C(I^(Fin (n + 1)), PUnit.{1}) →₀ ℤ) ⧸
      CubicalSingular.degenerateSubmodule ℤ PUnit.{1} (n + 1))
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [Submodule.Quotient.eq, htop]
    exact Submodule.mem_top
  show IsZero ((CubicalSingular.chainComplex ℤ PUnit.{1}).homology (n + 1))
  rw [← HomologicalComplex.exactAt_iff_isZero_homology, HomologicalComplex.exactAt_iff]
  exact ShortComplex.exact_of_isZero_X₂ _ (@ModuleCat.isZero_of_subsingleton _ _ _ hX)

/-- No singular `0`-cube is degenerate, so the cubical `0`-chains of a point are nonzero.
Catalogue: ht-con-cubical-singular-homology. -/
theorem chainComplex_punit_zero_nontrivial :
    Nontrivial ((CubicalSingular.chainComplex ℤ PUnit.{1}).X 0) := by
  change Nontrivial ((C(I^(Fin 0), PUnit.{1}) →₀ ℤ) ⧸
    CubicalSingular.degenerateSubmodule ℤ PUnit.{1} 0)
  refine ⟨⟨Submodule.Quotient.mk (Finsupp.single (ContinuousMap.const _ PUnit.unit) 1), 0, ?_⟩⟩
  rw [Ne, Submodule.Quotient.mk_eq_zero, CubicalSingular.degenerateSubmodule,
    Finsupp.mem_supported']
  intro h
  have := h (ContinuousMap.const _ PUnit.unit) fun hc => by
    obtain ⟨k, -⟩ := hc
    exact k.elim0
  simp only [Finsupp.single_eq_same, one_ne_zero] at this

/-- The cubical boundary of a singular `1`-cube `T` (a path) is `T(1) − T(0)`, as `0`-cubes.
Catalogue: ht-con-cubical-singular-homology. -/
theorem boundary_one_cube {X : Type} [TopologicalSpace X] (T : C(I^(Fin 1), X)) :
    CubicalSingular.boundary ℤ X 0 (Finsupp.single T 1) =
      Finsupp.single (ContinuousMap.const _ (T fun _ => 1)) 1 -
        Finsupp.single (ContinuousMap.const _ (T fun _ => 0)) 1 := by
  have h : ∀ ε : I, T.comp (Cube.face 0 ε) = ContinuousMap.const _ (T fun _ => ε) := by
    intro ε
    refine ContinuousMap.ext fun x => ?_
    simp only [ContinuousMap.comp_apply, Cube.face, ContinuousMap.coe_mk, ContinuousMap.const_apply]
    congr 1
    funext j
    rw [Fin.fin_one_eq_zero j]
    exact Fin.insertNth_apply_same _ _ _
  simp only [CubicalSingular.boundary, Finsupp.linearCombination_single, one_smul,
    Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
    CubicalSingular.faceSign, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rw [h, h]
  simp only [Fin.val_zero, pow_zero, one_mul, neg_smul, one_smul]
  exact (sub_eq_add_neg _ _).symm

/-- Davis–Kirk's category with models for cubical singular homology: the large category `TOP` of
spaces with the cubes `Iⁿ = I^(Fin n)`, `n ∈ ℕ`, as models (§2.7.1, p. 51). This checks that an
`ObjectProperty` of a large category can serve as models.
Catalogue: ht-def-category-with-models. -/
def topCubeModels : ObjectProperty TopCat.{0} :=
  fun X => ∃ n : ℕ, TopCat.of (I^(Fin n)) = X

/-- Every cube `Iⁿ` is a model of `topCubeModels`.
Catalogue: ht-def-category-with-models. -/
theorem cube_mem_topCubeModels (n : ℕ) : topCubeModels (TopCat.of (I^(Fin n))) :=
  ⟨n, rfl⟩

/-- `ℤ` concentrated in degree `0`, augmented by the identity `ℤ → ℤ`. -/
abbrev unitAug : ChainComplex.Augmented ℤ := Over.mk (𝟙 _)

/-- `ℤ` concentrated in degree `0`, augmented by the zero map `ℤ → ℤ`. -/
abbrev zeroAug : ChainComplex.Augmented ℤ :=
  Over.mk (0 : (ChainComplex.single₀ (ModuleCat ℤ)).obj (ModuleCat.of ℤ ℤ) ⟶ _)

/-- `ℤ` in degree `0` augmented by the identity is an acyclic augmented complex.
Catalogue: ht-def-acyclic-functor-acyclic-models. -/
theorem isAcyclic_unitAug : unitAug.IsAcyclic := by
  refine ⟨fun n x _ => ?_, fun x hx => ?_, fun y => ⟨y, rfl⟩⟩
  · have hs : Subsingleton
        (((ChainComplex.single₀ (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).X (n + 1)) :=
      ModuleCat.subsingleton_of_isZero
        (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega))
    rw [@Subsingleton.elim _ hs x 0]
    exact zero_mem _
  · have hx0 : x = 0 := hx
    rw [hx0]
    exact zero_mem _

/-- `ℤ` in degree `0` augmented by zero is not acyclic: its homology in degree `0` is `ℤ`, not
`0`, although it has no homology in positive degrees.
Catalogue: ht-def-acyclic-functor-acyclic-models. -/
theorem not_isAcyclic_zeroAug : ¬ zeroAug.IsAcyclic := by
  rintro ⟨-, -, h⟩
  obtain ⟨x, hx⟩ := h (1 : ℤ)
  exact zero_ne_one (α := ℤ) hx

/-- The discrete category on `Bool` with the single model `true`. -/
abbrev boolModels : ObjectProperty (Discrete Bool) := fun b => b = ⟨true⟩

/-- The functor on `Discrete Bool` sending `true` to `unitAug` and `false` to `zeroAug`. -/
abbrev boolFunctor : Discrete Bool ⥤ ChainComplex.Augmented ℤ :=
  Discrete.functor fun b => if b then unitAug else zeroAug

/-- A functor that is acyclic on the model `true` but not on the non-model `false` is acyclic:
acyclicity is tested on the models only.
Catalogue: ht-def-acyclic-functor-acyclic-models. -/
theorem isAcyclicFunctor_boolFunctor : boolModels.IsAcyclicFunctor boolFunctor := by
  rintro M (rfl : M = ⟨true⟩)
  exact isAcyclic_unitAug

/-- With no models, every functor (here the constant functor at `zeroAug`) is acyclic.
Catalogue: ht-def-acyclic-functor-acyclic-models. -/
theorem isAcyclicFunctor_no_models :
    ObjectProperty.IsAcyclicFunctor (fun _ : Discrete Bool => False)
      ((Functor.const _).obj zeroAug) :=
  fun _ h => h.elim

/-- The one-object discrete category, its object a model. -/
abbrev pointModels : ObjectProperty (Discrete PUnit.{1}) := fun _ => True

/-- The constant functor at `ℤ` in degree `0` (augmented by the identity) on the one-object
category is free on its one model, with basis `{1}` in degree `0`.
Catalogue: ht-def-free-functor-acyclic-models. -/
theorem isFreeFunctor_const_unitAug :
    pointModels.IsFreeFunctor ((Functor.const _).obj unitAug) := by
  intro q
  cases q with
  | zero =>
    refine ⟨fun _ => ({(1 : ℤ)} : Set ℤ), fun X => ⟨?_, ?_⟩⟩
    · rw [linearIndependent_iff']
      intro s g hs i hi
      have hsub : ∀ j, j = i := by
        rintro ⟨⟨⟨⟨⟩⟩, _⟩, ⟨b, hb⟩, ⟨⟨_⟩⟩⟩
        rcases i with ⟨⟨⟨⟨⟩⟩, _⟩, ⟨b', hb'⟩, ⟨⟨_⟩⟩⟩
        obtain rfl : b = (1 : ℤ) := hb
        obtain rfl : b' = (1 : ℤ) := hb'
        rfl
      rw [Finset.sum_eq_single i (fun j _ hj => absurd (hsub j) hj) (fun h => absurd hi h)] at hs
      rcases i with ⟨M, ⟨b, hb⟩, u⟩
      obtain rfl : b = (1 : ℤ) := hb
      exact (mul_one _).symm.trans hs
    · rcases X with ⟨⟨⟩⟩
      refine eq_top_iff.mpr fun x _ => ?_
      obtain ⟨y, rfl⟩ : ∃ y : ℤ, y = x := ⟨x, rfl⟩
      have hy : y = y • ((((Functor.const _).obj unitAug).map
          (𝟙 (⟨PUnit.unit⟩ : Discrete PUnit.{1}))).left.f 0).hom (1 : ℤ) := (mul_one y).symm
      rw [hy]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨⟨⟨PUnit.unit⟩, trivial⟩, ⟨(1 : ℤ), rfl⟩, 𝟙 _⟩, rfl⟩)
  | succ q =>
    refine ⟨fun _ => ∅, fun X => ⟨?_, ?_⟩⟩
    · rw [linearIndependent_iff']
      intro s g _ i _
      exact absurd i.2.1.2 (Set.notMem_empty _)
    · have hs : Subsingleton
          (((ChainComplex.single₀ (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).X (q + 1)) :=
        ModuleCat.subsingleton_of_isZero
          (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega))
      refine eq_top_iff.mpr fun x _ => ?_
      rw [@Subsingleton.elim _ hs x 0]
      exact zero_mem _

/-- With no models, the constant functor at `ℤ` in degree `0` is not free: a basis of `ℤ` cannot
be drawn from the (empty) images of models.
Catalogue: ht-def-free-functor-acyclic-models. -/
theorem not_isFreeFunctor_no_models :
    ¬ ObjectProperty.IsFreeFunctor (fun _ : Discrete PUnit.{1} => False)
      ((Functor.const _).obj unitAug) := by
  intro h
  obtain ⟨B, hB⟩ := h 0
  have hspan := (hB ⟨PUnit.unit⟩).2
  rw [Set.range_eq_empty_iff.mpr ⟨fun p => False.elim p.1.2⟩,
    Submodule.span_empty] at hspan
  exact one_ne_zero (α := ℤ) ((Submodule.eq_bot_iff _).mp hspan.symm (1 : ℤ) Submodule.mem_top)

end CubicalSanity

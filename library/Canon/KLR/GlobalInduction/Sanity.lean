/-
Tests for the global induction and restriction functors of the Khovanov–Lauda–Rouquier
algebras.
-/
import Canon.KLR.GlobalInduction
import Canon.Lemmas.GradedModule.FiniteGeneration
import Canon.Lemmas.GradedModule.InduceHom
import Canon.Lemmas.KLR.AugmentModule
import Canon.Lemmas.KLR.RestrictionExists
import Canon.Lemmas.KTheory.AmbientKrullSchmidt
import Canon.Lemmas.KTheory.Induction

/-!
# Tests for the global induction and restriction functors

The members of `Res M` are the restrictions `Res_{ν,ν'} (M_{ν+ν'})`, described through their
elements; each `Ind_{ν,ν'} (N_{ν,ν'})` is a direct summand of the member of `Ind N` at `ν + ν'`,
which is zero when all these summands are zero. Both functors send families with finitely
many members other than zero to such families. `Ind` sends families of finitely generated
modules, and families of finitely generated projective modules, to such families, and so does
`Res` for the algebras of a graph over a field. For the colours `0` and `1` joined by an edge,
the functors are evaluated on the one-dimensional modules of `R(0 + 1)` at the sequences `01`
and `10` and on the regular module of `R(0) ⊗ R(1)`.
-/

namespace KLRAlgebra.GlobalInductionSanity

universe u v

open CategoryTheory CategoryTheory.Limits GradedModuleCatB

open scoped TensorProduct

section General

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

section Res

variable (M : ∀ μ : Multiset I, GradedModuleCatB (grading c Q μ)) (ν ν' : Multiset I)

/-- The member of `Res M` at `(ν, ν')` is `Res_{ν,ν'} (M_{ν+ν'})`. -/
theorem globalRes_obj_apply :
    (globalRes c Q).obj M (ν, ν') = (parabolicRes c Q ν ν').obj (M (ν + ν')) :=
  rfl

/-- The member at `(ν, ν')` of the restriction of a morphism `f` is the restriction of the
member of `f` at `ν + ν'`. -/
theorem globalRes_map_apply {M M' : ∀ μ : Multiset I, GradedModuleCatB (grading c Q μ)}
    (f : M ⟶ M') (ν ν' : Multiset I) :
    (globalRes c Q).map f (ν, ν') = (parabolicRes c Q ν ν').map (f (ν + ν')) :=
  rfl

/-- The elements of the member of `Res M` at `(ν, ν')` are the elements `y` of `M_{ν+ν'}` with
`1_{ν,ν'} y = y`, where `1_{ν,ν'}` is the sum of the idempotents `1_{ij}` of the concatenated
sequences. -/
theorem exists_val_eq_iff (y : M (ν + ν')) :
    (∃ x : (globalRes c Q).obj M (ν, ν'), x.1 = y) ↔
      (∑ i : Seq ν, ∑ j : Seq ν', idem Q (i.append j)) • y = y := by
  have h1 : juxt Q ν ν' 1 = ∑ i : Seq ν, ∑ j : Seq ν', idem Q (i.append j) :=
    juxt_one Q ν ν'
  rw [← h1]
  exact ⟨by rintro ⟨x, rfl⟩; exact x.2, fun h => ⟨⟨y, h⟩, rfl⟩⟩

/-- A tensor `a ⊗ a'` of diagrams acts on the member of `Res M` at `(ν, ν')` as the two
diagrams placed side by side act on `M_{ν+ν'}`. -/
theorem tmul_smul_val (a : KLRAlgebra Q ν) (a' : KLRAlgebra Q ν')
    (x : (globalRes c Q).obj M (ν, ν')) :
    ((a ⊗ₜ[k] a') • x).1 = juxt Q ν ν' (a ⊗ₜ[k] a') • x.1 :=
  rfl

/-- An element of the member of `Res M` at `(ν, ν')` has degree `n` exactly when it has degree
`n` in `M_{ν+ν'}`: restriction does not shift the grading. -/
theorem mem_deg_iff (n : ℤ) (x : (globalRes c Q).obj M (ν, ν')) :
    x ∈ ((globalRes c Q).obj M (ν, ν')).deg n ↔ x.1 ∈ (M (ν + ν')).deg n :=
  Iff.rfl

/-- The restriction functors are additive, so they send zero modules to zero modules. -/
theorem isZero_parabolicRes_obj {X : GradedModuleCatB (grading c Q (ν + ν'))} (hX : IsZero X) :
    IsZero ((parabolicRes c Q ν ν').obj X) :=
  Functor.map_isZero (GradedModuleCatB.restrict _ _) hX

/-- `Res` sends a family with finitely many members other than zero to such a family: a weight
is a sum `ν + ν'` in finitely many ways. -/
theorem finite_support_globalRes (hM : {μ | ¬IsZero (M μ)}.Finite) :
    {p | ¬IsZero ((globalRes c Q).obj M p)}.Finite := by
  have h1 : {p : Multiset I × Multiset I | ¬IsZero ((globalRes c Q).obj M p)} ⊆
      ⋃ μ ∈ {μ | ¬IsZero (M μ)}, {p | p ∈ Multiset.antidiagonal μ} := fun p hp =>
    Set.mem_biUnion (x := p.1 + p.2)
      (fun h => hp (isZero_parabolicRes_obj c Q p.1 p.2 h)) (Multiset.mem_antidiagonal.2 rfl)
  exact (hM.biUnion fun μ _ => (Multiset.antidiagonal μ).finite_toSet).subset h1

end Res

section Ind

variable (N : ∀ p : Multiset I × Multiset I,
  GradedModuleCatB (Submodule.tensorGrading (grading c Q p.1) (grading c Q p.2)))

/-- Each module `Ind_{ν,ν'} (N_{ν,ν'})` is a direct summand of the member of `Ind N` at
`ν + ν'`. -/
theorem exists_retract (ν ν' : Multiset I) :
    ∃ (i : (parabolicInd c Q ν ν').obj (N (ν, ν')) ⟶ (globalInd c Q).obj N (ν + ν'))
      (r : (globalInd c Q).obj N (ν + ν') ⟶ (parabolicInd c Q ν ν').obj (N (ν, ν'))),
      i ≫ r = 𝟙 _ :=
  ⟨biproduct.ι (fun q : {p : Multiset I × Multiset I // p.1 + p.2 = ν + ν'} =>
      (congrModule c Q q.2).obj ((parabolicInd c Q q.1.1 q.1.2).obj (N q.1))) ⟨(ν, ν'), rfl⟩,
    biproduct.π (fun q : {p : Multiset I × Multiset I // p.1 + p.2 = ν + ν'} =>
      (congrModule c Q q.2).obj ((parabolicInd c Q q.1.1 q.1.2).obj (N q.1))) ⟨(ν, ν'), rfl⟩,
    biproduct.ι_π_self _ _⟩

/-- The induction functors are additive, so they send zero modules to zero modules. -/
theorem isZero_parabolicInd_obj {ν ν' : Multiset I}
    {X : GradedModuleCatB (Submodule.tensorGrading (grading c Q ν) (grading c Q ν'))}
    (hX : IsZero X) : IsZero ((parabolicInd c Q ν ν').obj X) :=
  Functor.map_isZero (GradedModuleCatB.induce _ _) hX

/-- The member of `Ind N` at `μ` is zero when the modules `N_{ν,ν'}` with `ν + ν' = μ` are
zero: it has no other summand. -/
theorem isZero_globalInd_obj (μ : Multiset I)
    (h : ∀ p : Multiset I × Multiset I, p.1 + p.2 = μ → IsZero (N p)) :
    IsZero ((globalInd c Q).obj N μ) := by
  refine (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext' _ _ fun q => ?_)
  obtain ⟨⟨ν, ν'⟩, rfl⟩ := q
  exact (isZero_parabolicInd_obj c Q (h (ν, ν') rfl)).eq_of_src _ _

/-- `Ind` sends a family with finitely many members other than zero to such a family. -/
theorem finite_support_globalInd (hN : {p | ¬IsZero (N p)}.Finite) :
    {μ | ¬IsZero ((globalInd c Q).obj N μ)}.Finite := by
  classical
  refine (hN.image fun p => p.1 + p.2).subset fun μ hμ => ?_
  by_contra h
  refine hμ (isZero_globalInd_obj c Q N μ fun p hp => ?_)
  by_contra hp'
  exact h ⟨p, hp', hp⟩

/-- `Ind` sends a family of finitely generated modules to such a family. -/
theorem finite_globalInd_obj
    (hN : ∀ p, Module.Finite (KLRAlgebra Q p.1 ⊗[k] KLRAlgebra Q p.2) (N p)) (μ : Multiset I) :
    Module.Finite (KLRAlgebra Q μ) ((globalInd c Q).obj N μ) := by
  refine finite_biproduct _ fun q => ?_
  obtain ⟨⟨ν, ν'⟩, rfl⟩ := q
  have := hN (ν, ν')
  exact finite_induce _ (N (ν, ν'))

/-- `Ind` sends a family of finitely generated projective modules to such a family: induction
takes projectives to projectives. -/
theorem isFGProjective_globalInd_obj (hN : ∀ p, isFGProjective _ (N p)) (μ : Multiset I) :
    isFGProjective (grading c Q μ) ((globalInd c Q).obj N μ) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin {p : Multiset I × Multiset I // p.1 + p.2 = μ}
  let S : {p : Multiset I × Multiset I // p.1 + p.2 = μ} → GradedModuleCatB (grading c Q μ) :=
    fun q => (congrModule c Q q.2).obj ((parabolicInd c Q q.1.1 q.1.2).obj (N q.1))
  have h1 : ∀ q, isFGProjective (grading c Q μ) (S q) := fun q => by
    obtain ⟨⟨ν, ν'⟩, rfl⟩ := q
    change isFGProjective _ ((parabolicInd c Q ν ν').obj (N (ν, ν')))
    exact isFGProjective_induce _ _ (hN (ν, ν'))
  have := Fintype.ofFinite {p : Multiset I × Multiset I // p.1 + p.2 = μ}
  obtain ⟨i, r, h2⟩ : ∃ (i : (⨁ S) ⟶ ⨁ fun j => S (e.symm j))
      (r : (⨁ fun j => S (e.symm j)) ⟶ ⨁ S), i ≫ r = 𝟙 (⨁ S) := by
    refine ⟨biproduct.lift fun j => biproduct.π S (e.symm j),
      biproduct.desc fun j => biproduct.ι S (e.symm j), ?_⟩
    rw [biproduct.lift_desc, Equiv.sum_comp e.symm fun q => biproduct.π S q ≫ biproduct.ι S q]
    exact IsBilimit.total (biproduct.isBilimit S)
  have h3 := isFGProjective_biproduct (fun j => S (e.symm j)) fun j => h1 (e.symm j)
  have := h3.1
  have := h3.2
  have h4 : r.1.comp i.1 = LinearMap.id := by
    have h5 := congrArg (fun f : (⨁ S) ⟶ (⨁ S) => f.1) h2
    simpa only [comp_val, id_val] using h5
  exact ⟨Module.Finite.of_surjective r.1 fun y => ⟨i.1 y, LinearMap.congr_fun h4 y⟩,
    Module.Projective.of_split i.1 r.1 h4⟩

end Ind

end General

section Graph

variable {I : Type u} {k : Type v} [Field k] (G : SimpleGraph I)
  (M : ∀ μ : Multiset I, GradedModuleCatB (grading (graphForm G) (graphDatum (k := k) G) μ))

/-- For a graph, `Res` sends a family of finitely generated modules to such a family: the
module `1_{ν,ν'} R(ν + ν')` is finitely generated over `R(ν) ⊗ R(ν')`. -/
theorem finite_globalRes_obj
    (hM : ∀ μ, Module.Finite (KLRAlgebra (graphDatum (k := k) G) μ) (M μ))
    (p : Multiset I × Multiset I) :
    Module.Finite
      (KLRAlgebra (graphDatum (k := k) G) p.1 ⊗[k] KLRAlgebra (graphDatum (k := k) G) p.2)
      ((globalRes (graphForm G) (graphDatum (k := k) G)).obj M p) :=
  finite_restrict_obj _ _ (isFGProjective_parabolicRes_regular G p.1 p.2).1 (hM (p.1 + p.2))

/-- For a graph, `Res` sends a family of finitely generated projective modules to such a
family: restriction takes projectives to projectives. -/
theorem isFGProjective_globalRes_obj (hM : ∀ μ, isFGProjective _ (M μ))
    (p : Multiset I × Multiset I) :
    isFGProjective _ ((globalRes (graphForm G) (graphDatum (k := k) G)).obj M p) :=
  isFGProjective_parabolicRes_obj G p.1 p.2 (hM (p.1 + p.2))

end Graph

section Examples

/-- There is a family of modules with a given member at the weight `0 + 1` and all other
members zero. -/
theorem exists_family_example
    (X : GradedModuleCatB (grading (graphForm (⊤ : SimpleGraph (Fin 2)))
      (graphDatum (k := ℚ) (⊤ : SimpleGraph (Fin 2))) ({0} + {1}))) :
    ∃ M : ∀ μ : Multiset (Fin 2), GradedModuleCatB (grading (graphForm (⊤ : SimpleGraph (Fin 2)))
        (graphDatum (k := ℚ) (⊤ : SimpleGraph (Fin 2))) μ),
      M ({0} + {1}) = X ∧ ∀ μ, μ ≠ {0} + {1} → IsZero (M μ) :=
  ⟨Function.update (fun μ => zeroObj _) ({0} + {1}) X, Function.update_self _ _ _,
    fun μ hμ => by
      rw [Function.update_of_ne hμ]
      exact isZero_zeroObj⟩

/-- For the colours `0` and `1` joined by an edge and a family `M` whose member at `0 + 1` is
the one-dimensional module at the sequence `10`, the member of `Res M` at `(0, 1)` is zero:
the idempotent `1_{01}` acts on this module as zero. -/
theorem res_second_eq_zero_example
    (M : ∀ μ : Multiset (Fin 2), GradedModuleCatB (grading (graphForm (⊤ : SimpleGraph (Fin 2)))
      (graphDatum (k := ℚ) (⊤ : SimpleGraph (Fin 2))) μ))
    (hM : M ({0} + {1}) = augmentModuleSecond (graphForm (⊤ : SimpleGraph (Fin 2)))
      (graphDatum (k := ℚ) (⊤ : SimpleGraph (Fin 2))) Fin.zero_ne_one graphForm_top_add_ne_zero)
    (x : (globalRes (graphForm (⊤ : SimpleGraph (Fin 2)))
      (graphDatum (k := ℚ) (⊤ : SimpleGraph (Fin 2)))).obj M ({0}, {1})) : x = 0 := by
  have h : ∀ x : (parabolicRes (graphForm (⊤ : SimpleGraph (Fin 2)))
      (graphDatum (k := ℚ) (⊤ : SimpleGraph (Fin 2))) {0} {1}).obj (M ({0} + {1})), x = 0 := by
    rw [hM]
    refine restrict_obj_eq_zero _ _ fun y => ?_
    rw [juxt_coe_one]
    exact splitIdem_smul_augmentModuleSecond _ _ _ _ y
  exact h x

/-- For the colours `0` and `1` joined by an edge and a family `M` whose member at `0 + 1` is
the one-dimensional module at the sequence `01`, the member of `Res M` at `(0, 1)` has an
element of degree `0` other than zero: the idempotent `1_{01}` acts on this module as the
identity, and restriction does not shift the grading. -/
theorem res_first_ne_zero_example
    (M : ∀ μ : Multiset (Fin 2), GradedModuleCatB (grading (graphForm (⊤ : SimpleGraph (Fin 2)))
      (graphDatum (k := ℚ) (⊤ : SimpleGraph (Fin 2))) μ))
    (hM : M ({0} + {1}) = augmentModuleFirst (graphForm (⊤ : SimpleGraph (Fin 2)))
      (graphDatum (k := ℚ) (⊤ : SimpleGraph (Fin 2))) Fin.zero_ne_one graphForm_top_add_ne_zero) :
    ∃ x ∈ ((globalRes (graphForm (⊤ : SimpleGraph (Fin 2)))
      (graphDatum (k := ℚ) (⊤ : SimpleGraph (Fin 2)))).obj M ({0}, {1})).deg 0, x ≠ 0 := by
  change ∃ x ∈ ((parabolicRes (graphForm (⊤ : SimpleGraph (Fin 2)))
    (graphDatum (k := ℚ) (⊤ : SimpleGraph (Fin 2))) {0} {1}).obj (M ({0} + {1}))).deg 0, x ≠ 0
  rw [hM]
  obtain ⟨x, hx⟩ := exists_ne_zero_augmentModuleFirst (graphForm (⊤ : SimpleGraph (Fin 2)))
    (graphDatum (k := ℚ) (⊤ : SimpleGraph (Fin 2))) Fin.zero_ne_one graphForm_top_add_ne_zero
  refine exists_restrict_obj_ne_zero _ _ (mem_deg_zero_augmentModuleFirst _ _ _ _ x) ?_ hx
  rw [juxt_coe_one]
  exact splitIdem_smul_augmentModuleFirst _ _ _ _ x

/-- For the colours `0` and `1` joined by an edge and a family `N` whose member at `(0, 1)` is
the regular module of `R(0) ⊗ R(1)`, there is a morphism other than zero from the member of
`Ind N` at `0 + 1` to the one-dimensional module at the sequence `01`: the module induced from
`R(0) ⊗ R(1)` is a summand of this member, and induction does not shift the grading. -/
theorem ind_hom_first_ne_zero_example
    (N : ∀ p : Multiset (Fin 2) × Multiset (Fin 2), GradedModuleCatB (Submodule.tensorGrading
      (grading (graphForm (⊤ : SimpleGraph (Fin 2)))
        (graphDatum (k := ℚ) (⊤ : SimpleGraph (Fin 2))) p.1)
      (grading (graphForm (⊤ : SimpleGraph (Fin 2)))
        (graphDatum (k := ℚ) (⊤ : SimpleGraph (Fin 2))) p.2)))
    (hN : N ({0}, {1}) = regular _) :
    ∃ f : (globalInd (graphForm (⊤ : SimpleGraph (Fin 2)))
        (graphDatum (k := ℚ) (⊤ : SimpleGraph (Fin 2)))).obj N ({0} + {1}) ⟶
      augmentModuleFirst (graphForm (⊤ : SimpleGraph (Fin 2)))
        (graphDatum (k := ℚ) (⊤ : SimpleGraph (Fin 2))) Fin.zero_ne_one
        graphForm_top_add_ne_zero, f ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_ne_zero_augmentModuleFirst (graphForm (⊤ : SimpleGraph (Fin 2)))
    (graphDatum (k := ℚ) (⊤ : SimpleGraph (Fin 2))) Fin.zero_ne_one graphForm_top_add_ne_zero
  have h1 : ∃ g : (parabolicInd (graphForm (⊤ : SimpleGraph (Fin 2)))
      (graphDatum (k := ℚ) (⊤ : SimpleGraph (Fin 2))) {0} {1}).obj (N ({0}, {1})) ⟶
        augmentModuleFirst (graphForm (⊤ : SimpleGraph (Fin 2)))
          (graphDatum (k := ℚ) (⊤ : SimpleGraph (Fin 2))) Fin.zero_ne_one
          graphForm_top_add_ne_zero, g ≠ 0 := by
    rw [hN]
    refine exists_hom_induce_obj_regular_ne_zero _ _
      (mem_deg_zero_augmentModuleFirst _ _ _ _ x) ?_ hx
    rw [juxt_coe_one]
    exact splitIdem_smul_augmentModuleFirst _ _ _ _ x
  obtain ⟨g, hg⟩ := h1
  obtain ⟨i, r, hir⟩ := exists_retract (graphForm (⊤ : SimpleGraph (Fin 2)))
    (graphDatum (k := ℚ) (⊤ : SimpleGraph (Fin 2))) N {0} {1}
  refine ⟨r ≫ g, fun h => hg ?_⟩
  rw [← Category.id_comp g, ← hir, Category.assoc, h, comp_zero]

/-- For the colours `0` and `1` joined by an edge and a family `N` whose members other than the
one at `(0, 1)` are zero, every morphism from the member of `Ind N` at `0 + 1` to the
one-dimensional module at the sequence `10` is zero: the idempotent `1_{01}` acts on this module
as zero. -/
theorem ind_hom_second_eq_zero_example
    (N : ∀ p : Multiset (Fin 2) × Multiset (Fin 2), GradedModuleCatB (Submodule.tensorGrading
      (grading (graphForm (⊤ : SimpleGraph (Fin 2)))
        (graphDatum (k := ℚ) (⊤ : SimpleGraph (Fin 2))) p.1)
      (grading (graphForm (⊤ : SimpleGraph (Fin 2)))
        (graphDatum (k := ℚ) (⊤ : SimpleGraph (Fin 2))) p.2)))
    (hN : ∀ p, p ≠ ({0}, {1}) → IsZero (N p))
    (f : (globalInd (graphForm (⊤ : SimpleGraph (Fin 2)))
        (graphDatum (k := ℚ) (⊤ : SimpleGraph (Fin 2)))).obj N ({0} + {1}) ⟶
      augmentModuleSecond (graphForm (⊤ : SimpleGraph (Fin 2)))
        (graphDatum (k := ℚ) (⊤ : SimpleGraph (Fin 2))) Fin.zero_ne_one
        graphForm_top_add_ne_zero) : f = 0 := by
  have hcongr : ∀ {ν μ : Multiset (Fin 2)} (e : ν = μ)
      {X : GradedModuleCatB (grading (graphForm (⊤ : SimpleGraph (Fin 2)))
        (graphDatum (k := ℚ) (⊤ : SimpleGraph (Fin 2))) ν)},
      IsZero X → IsZero ((congrModule (graphForm (⊤ : SimpleGraph (Fin 2)))
        (graphDatum (k := ℚ) (⊤ : SimpleGraph (Fin 2))) e).obj X) := by
    intro ν μ e X hX
    subst e
    exact hX
  have key : ∀ g : (parabolicInd (graphForm (⊤ : SimpleGraph (Fin 2)))
      (graphDatum (k := ℚ) (⊤ : SimpleGraph (Fin 2))) {0} {1}).obj (N ({0}, {1})) ⟶
        augmentModuleSecond (graphForm (⊤ : SimpleGraph (Fin 2)))
          (graphDatum (k := ℚ) (⊤ : SimpleGraph (Fin 2))) Fin.zero_ne_one
          graphForm_top_add_ne_zero, g = 0 := by
    refine fun g => hom_induce_obj_eq_zero _ _ (fun y => ?_) g
    rw [juxt_coe_one]
    exact splitIdem_smul_augmentModuleSecond _ _ _ _ y
  refine biproduct.hom_ext' _ _ fun q => ?_
  obtain ⟨p, hp⟩ := q
  by_cases hq : p = ({0}, {1})
  · subst hq
    exact (key _).trans comp_zero.symm
  · exact (hcongr _ (isZero_parabolicInd_obj _ _ (hN p hq))).eq_of_src _ _

end Examples

end KLRAlgebra.GlobalInductionSanity

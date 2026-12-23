import Canon.Lemmas.Export.Higher.ReedyFibrantExamples
import Canon.Lemmas.HigherCat.DiscreteSegal
import Canon.HigherCat.NUple

/-!
# Slices that depend on the frozen index

A discrete double simplicial space whose level at `(a, b)` consists of the symmetric families
of `a`-simplices of the inner horn `Λ[2, 1]`, indexed by pairs of vertices of `Δ[b]`, that are
trivial on the diagonal.  It is a point for `b = 0` and the horn for `b = 1`, so it satisfies
the Segal condition at the first level of the second index and not at the second.

## Main results

* `Export.symmetricFamilies`
* `Export.isSegalSpace_slice_symmetricFamilies_zero`
* `Export.not_isStrictSegal_symmetricFamiliesSlice_one`
-/

open CategoryTheory Simplicial Opposite

namespace Export

/-- The inner horn. -/
abbrev innerHornTwo : SSet.{0} := Λ[2, 1]

/-- The simplices of the horn degenerate on its first vertex. -/
noncomputable def innerHornTwoBase (a : SimplexCategory) : innerHornTwo.obj (op a) :=
  ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const a ⦋2⦌ 0), by
    rw [SSet.mem_horn_iff, Set.ne_univ_iff_exists_notMem]
    refine ⟨2, ?_⟩
    rintro (⟨x, hx⟩ | h)
    · exact absurd (show (0 : Fin 3) = 2 from hx) (by decide)
    · exact absurd (show (2 : Fin 3) = 1 from h) (by decide)⟩

theorem map_innerHornTwoBase {a a' : SimplexCategory} (θ : a' ⟶ a) :
    innerHornTwo.map θ.op (innerHornTwoBase a) = innerHornTwoBase a' :=
  Subtype.ext (by rfl)

/-- Symmetric families of simplices of the horn, trivial on the diagonal. -/
noncomputable def symmetricFamiliesSets : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type where
  obj k := {φ : Fin ((k.unop 1).len + 1) → Fin ((k.unop 1).len + 1) →
      innerHornTwo.obj (op (k.unop 0)) //
    (∀ i, φ i i = innerHornTwoBase _) ∧ ∀ i j, φ i j = φ j i}
  map θ := ↾fun φ ↦ ⟨fun i j ↦ innerHornTwo.map (θ.unop 0).op
      (φ.1 ((θ.unop 1).toOrderHom i) ((θ.unop 1).toOrderHom j)),
    fun _ ↦ (congrArg _ (φ.2.1 _)).trans (map_innerHornTwoBase _),
    fun _ _ ↦ congrArg _ (φ.2.2 _ _)⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (funext fun _ ↦ funext fun _ ↦
    Functor.map_id_apply innerHornTwo _ _)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (funext fun _ ↦ funext fun _ ↦
    Functor.map_comp_apply innerHornTwo _ _ _)

/-- The double simplicial space of these families. -/
noncomputable def symmetricFamilies : HigherCat.NUpleSimplicialSpace.{0} 2 :=
  symmetricFamiliesSets ⋙ SimplicialObject.const Type

/-- The simplicial set in the first index at a value of the second. -/
noncomputable def symmetricFamiliesSlice (k : Fin 2 → SimplexCategory) : SSet.{0} :=
  (HigherCat.sliceFunctor 0 k).op ⋙ symmetricFamiliesSets

/-- At level `0` of the second index there is one family of each degree. -/
theorem subsingleton_symmetricFamiliesSlice (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((symmetricFamiliesSlice fun _ ↦ ⦋0⦌).obj n) :=
  ⟨fun φ ψ ↦ Subtype.ext (funext fun i ↦ funext fun j ↦ by
    have hij : i = j := Fin.ext (by
      have hi : (i : ℕ) < 1 := i.isLt
      have hj : (j : ℕ) < 1 := j.isLt
      omega)
    subst hij
    rw [φ.2.1, ψ.2.1])⟩

/-- A symmetric family on two points is its value on the pair. -/
noncomputable def twoPointFamilyEquiv (a : SimplexCategory) :
    {φ : Fin 2 → Fin 2 → innerHornTwo.obj (op a) //
      (∀ i, φ i i = innerHornTwoBase a) ∧ ∀ i j, φ i j = φ j i} ≃ innerHornTwo.obj (op a) where
  toFun φ := φ.1 0 1
  invFun x := ⟨fun i j ↦ if i = j then innerHornTwoBase a else x,
    fun _ ↦ if_pos rfl, fun i j ↦ by simp only [eq_comm]⟩
  left_inv φ := by
    refine Subtype.ext (funext fun i ↦ funext fun j ↦ ?_)
    show (if i = j then innerHornTwoBase a else φ.1 0 1) = φ.1 i j
    split_ifs with h
    · subst h; exact (φ.2.1 i).symm
    · fin_cases i <;> fin_cases j
      · exact absurd rfl h
      · rfl
      · exact φ.2.2 _ _
      · exact absurd rfl h
  right_inv x := (if_neg (show ¬ (0 : Fin 2) = 1 by decide) :
    (if (0 : Fin 2) = 1 then innerHornTwoBase a else x) = x)

/-- At level `1` of the second index the families are the simplices of the horn. -/
noncomputable def symmetricFamiliesSliceIso :
    symmetricFamiliesSlice (fun _ ↦ ⦋1⦌) ≅ innerHornTwo :=
  NatIso.ofComponents (fun n ↦ (twoPointFamilyEquiv n.unop).toIso)
    (fun {n m} θ ↦ by
      refine ConcreteCategory.hom_ext _ _ fun φ ↦ ?_
      simp [symmetricFamiliesSlice, symmetricFamiliesSets, twoPointFamilyEquiv,
        HigherCat.sliceFunctor]
      rfl)

/-- The slice at level `0` of the second index is Reedy fibrant and Segal. -/
theorem isSegalSpace_slice_symmetricFamilies_zero :
    IsReedyFibrant (symmetricFamilies.slice 0 fun _ ↦ ⦋0⦌) ∧
      HigherCat.IsSegalSpace (symmetricFamilies.slice 0 fun _ ↦ ⦋0⦌) := by
  let K := symmetricFamiliesSlice fun _ ↦ ⦋0⦌
  have hs : ∀ n, Subsingleton (K.obj n) := subsingleton_symmetricFamiliesSlice
  have hne : ∀ n, Nonempty (K.obj n) := fun n ↦
    ⟨⟨fun _ _ ↦ innerHornTwoBase _, fun _ ↦ rfl, fun _ _ ↦ rfl⟩⟩
  refine ⟨isReedyFibrant_comp_const K, fun _ ↦ HigherCat.discrete_kanComplex _,
    (HigherCat.forall_isHomotopyPullback_comp_discrete_iff_isStrictSegal K).2 ?_⟩
  rw [HigherCat.isStrictSegal_iff_forall_isPullback]
  intro m n
  refine (Limits.Types.isPullback_iff _ _ _ _).2
    ⟨HigherCat.map_subinterval_comp_map_const K m n, fun x y _ ↦ (hs _).elim x y, fun x y _ ↦ ?_⟩
  obtain ⟨z⟩ := hne (op ⦋m + n⦌)
  exact ⟨z, (hs _).elim _ _, (hs _).elim _ _⟩

/-- The slice at level `1` of the second index is not strict Segal. -/
theorem not_isStrictSegal_symmetricFamiliesSlice_one :
    ¬ (symmetricFamiliesSlice fun _ ↦ ⦋1⦌).IsStrictSegal := fun h1 ↦ by
  refine HigherCat.not_isStrictSegal_horn_two_one.{0} ?_
  rw [HigherCat.isStrictSegal_iff_forall_isPullback] at h1 ⊢
  intro m n
  let e := symmetricFamiliesSliceIso
  exact (h1 m n).of_iso (e.app _) (e.app _) (e.app _) (e.app _) (e.hom.naturality _)
    (e.hom.naturality _) (e.hom.naturality _) (e.hom.naturality _)

end Export

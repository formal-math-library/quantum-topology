/-
Monomial morphisms of the additive envelope of a preadditive category.
-/
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Monomial morphisms of the additive envelope

The additive envelope `Mat_ C` of a preadditive category `C` has the finite families of objects
of `C` as objects and the matrices of morphisms as morphisms. A *monomial* morphism
`Mat_.mono e φ` from a family `M` to a family `N` is given by a map `e` of the index sets and a
morphism `φ i : M.X i ⟶ N.X (e i)` for every index: the row `i` of its matrix has the single
entry `φ i`, in the column `e i`.

Monomial morphisms are closed under composition, they contain the identities, and the composite
of a matrix with a monomial morphism on either side is computed without sums. The structure
isomorphisms of the tensor product on `Mat_ C` are monomial.
-/

open CategoryTheory

universe v u

namespace CategoryTheory.Mat_

variable {C : Type u} [Category.{v} C] [Preadditive C]

open Classical in
/-- The monomial morphism of a map `e` of index sets and a family of morphisms
`φ i : M.X i ⟶ N.X (e i)`: the matrix whose entry at `(i, j)` is `φ i` when `e i = j` and zero
otherwise. -/
noncomputable def mono {M N : Mat_ C} (e : M.ι → N.ι) (φ : ∀ i, M.X i ⟶ N.X (e i)) : M ⟶ N :=
  fun i j => if h : e i = j then φ i ≫ eqToHom (congrArg N.X h) else 0

section

variable {M N K : Mat_ C}

/-- The entry of a monomial morphism in the column chosen by the index map. -/
@[simp]
theorem mono_apply_self (e : M.ι → N.ι) (φ : ∀ i, M.X i ⟶ N.X (e i)) (i : M.ι) :
    mono e φ i (e i) = φ i := by
  simp [mono]

/-- The entries of a monomial morphism off the graph of the index map vanish. -/
theorem mono_apply_of_ne (e : M.ι → N.ι) (φ : ∀ i, M.X i ⟶ N.X (e i)) {i : M.ι} {j : N.ι}
    (h : e i ≠ j) : mono e φ i j = 0 := by
  simp [mono, h]

/-- A nonzero entry of a monomial morphism lies on the graph of the index map. -/
theorem eq_of_mono_apply_ne_zero (e : M.ι → N.ι) (φ : ∀ i, M.X i ⟶ N.X (e i)) {i : M.ι} {j : N.ι}
    (h : mono e φ i j ≠ 0) : e i = j :=
  by_contra fun hne => h (mono_apply_of_ne e φ hne)

/-- The entry of a monomial morphism in a column that is the image of the row. -/
theorem mono_apply_of_eq (e : M.ι → N.ι) (φ : ∀ i, M.X i ⟶ N.X (e i)) {i : M.ι} {j : N.ι}
    (h : e i = j) : mono e φ i j = φ i ≫ eqToHom (congrArg N.X h) := by
  simp [mono, h]

/-- A monomial morphism followed by a matrix: the row `i` of the composite is the row `e i` of
the matrix composed with `φ i`. -/
@[simp]
theorem mono_comp_apply (e : M.ι → N.ι) (φ : ∀ i, M.X i ⟶ N.X (e i)) (G : N ⟶ K) (i : M.ι)
    (k : K.ι) : (mono e φ ≫ G) i k = φ i ≫ G (e i) k := by
  rw [comp_apply, Finset.sum_eq_single (e i)]
  · rw [mono_apply_self]
  · intro j _ hj
    rw [mono_apply_of_ne e φ (Ne.symm hj), Limits.zero_comp]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A matrix followed by a monomial morphism with injective index map: the column `e j` of the
composite is the column `j` of the matrix composed with `φ j`. -/
theorem comp_mono_apply (F : K ⟶ M) (e : M.ι → N.ι) (he : Function.Injective e)
    (φ : ∀ i, M.X i ⟶ N.X (e i)) (k : K.ι) (j : M.ι) :
    (F ≫ mono e φ) k (e j) = F k j ≫ φ j := by
  rw [comp_apply, Finset.sum_eq_single j]
  · rw [mono_apply_self]
  · intro i _ hi
    rw [mono_apply_of_ne e φ (fun h => hi (he h)), Limits.comp_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A matrix followed by a monomial morphism: the columns outside the range of the index map
vanish. -/
theorem comp_mono_apply_of_forall_ne (F : K ⟶ M) (e : M.ι → N.ι)
    (φ : ∀ i, M.X i ⟶ N.X (e i)) (k : K.ι) {j : N.ι} (h : ∀ i, e i ≠ j) :
    (F ≫ mono e φ) k j = 0 := by
  rw [comp_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [mono_apply_of_ne e φ (h i), Limits.comp_zero]

/-- Two monomial morphisms are equal when their index maps agree and their components agree
along the identification of the targets. -/
theorem mono_congr {e e' : M.ι → N.ι} {φ : ∀ i, M.X i ⟶ N.X (e i)}
    {φ' : ∀ i, M.X i ⟶ N.X (e' i)}
    (h : ∀ i, ∃ hi : e i = e' i, φ i ≫ eqToHom (congrArg N.X hi) = φ' i) :
    mono e φ = mono e' φ' := by
  obtain rfl : e = e' := funext fun i => (h i).1
  have hφ : φ = φ' := funext fun i => by
    obtain ⟨_, hi⟩ := h i
    simpa using hi
  rw [hφ]

/-- The identity is the monomial morphism of the identity map and the identity morphisms. -/
theorem id_eq_mono (M : Mat_ C) : 𝟙 M = mono (M := M) (N := M) id fun i => 𝟙 (M.X i) := by
  classical
  ext i j
  by_cases h : i = j
  · subst h
    rw [id_apply_self]
    exact (mono_apply_self (M := M) (N := M) id (fun i => 𝟙 (M.X i)) i).symm
  · rw [id_apply_of_ne _ _ _ h, mono_apply_of_ne _ _ h]

/-- The composite of two monomial morphisms is the monomial morphism of the composite index map
and the composite components. -/
theorem mono_comp_mono (e : M.ι → N.ι) (φ : ∀ i, M.X i ⟶ N.X (e i)) (e' : N.ι → K.ι)
    (φ' : ∀ j, N.X j ⟶ K.X (e' j)) :
    mono e φ ≫ mono e' φ' = mono (M := M) (N := K) (e' ∘ e) fun i => φ i ≫ φ' (e i) := by
  ext i k
  rw [mono_comp_apply]
  by_cases h : e' (e i) = k
  · subst h
    rw [mono_apply_self]
    exact (mono_apply_self (M := M) (N := K) (e' ∘ e) (fun i => φ i ≫ φ' (e i)) i).symm
  · rw [mono_apply_of_ne _ _ h, Limits.comp_zero]
    exact (mono_apply_of_ne (M := M) (N := K) (e' ∘ e) _ h).symm

/-- Two matrices are equal when their entries agree in all columns of the form `e j`, for a
surjective map `e` onto the index set of the target. -/
theorem hom_ext_of_surjective {J : Type*} (e : J → N.ι) (he : Function.Surjective e)
    {f g : M ⟶ N} (h : ∀ i j, f i (e j) = g i (e j)) : f = g := by
  ext i j
  obtain ⟨j, rfl⟩ := he j
  exact h i j

/-- The isomorphism formed by two monomial morphisms whose index maps are inverse to each other
and whose components are inverse to each other, along the identifications of the indices. -/
noncomputable def monoIso (e : M.ι → N.ι) (e' : N.ι → M.ι) (φ : ∀ i, M.X i ⟶ N.X (e i))
    (ψ : ∀ j, N.X j ⟶ M.X (e' j))
    (h₁ : ∀ i, ∃ hi : e' (e i) = i, (φ i ≫ ψ (e i)) ≫ eqToHom (congrArg M.X hi) = 𝟙 (M.X i))
    (h₂ : ∀ j, ∃ hj : e (e' j) = j, (ψ j ≫ φ (e' j)) ≫ eqToHom (congrArg N.X hj) = 𝟙 (N.X j)) :
    M ≅ N where
  hom := mono e φ
  inv := mono e' ψ
  hom_inv_id := by
    rw [mono_comp_mono, id_eq_mono]
    exact mono_congr h₁
  inv_hom_id := by
    rw [mono_comp_mono, id_eq_mono]
    exact mono_congr h₂

/-! ### Comonomial morphisms -/

open Classical in
/-- The comonomial morphism of a map `e` from the index set of the target to the index set of
the source and a family of morphisms `φ j : M.X (e j) ⟶ N.X j`: the matrix whose entry at
`(i, j)` is `φ j` when `e j = i` and zero otherwise. The column `j` of its matrix has the single
entry `φ j`, in the row `e j`. -/
noncomputable def comono (e : N.ι → M.ι) (φ : ∀ j, M.X (e j) ⟶ N.X j) : M ⟶ N :=
  fun i j => if h : e j = i then eqToHom (congrArg M.X h.symm) ≫ φ j else 0

/-- The entry of a comonomial morphism in the row chosen by the index map. -/
@[simp]
theorem comono_apply_self (e : N.ι → M.ι) (φ : ∀ j, M.X (e j) ⟶ N.X j) (j : N.ι) :
    comono e φ (e j) j = φ j := by
  simp [comono]

/-- The entries of a comonomial morphism off the graph of the index map vanish. -/
theorem comono_apply_of_ne (e : N.ι → M.ι) (φ : ∀ j, M.X (e j) ⟶ N.X j) {i : M.ι} {j : N.ι}
    (h : e j ≠ i) : comono e φ i j = 0 := by
  simp [comono, h]

/-- A nonzero entry of a comonomial morphism lies on the graph of the index map. -/
theorem eq_of_comono_apply_ne_zero (e : N.ι → M.ι) (φ : ∀ j, M.X (e j) ⟶ N.X j) {i : M.ι}
    {j : N.ι} (h : comono e φ i j ≠ 0) : e j = i :=
  by_contra fun hne => h (comono_apply_of_ne e φ hne)

/-- A matrix followed by a comonomial morphism: the column `j` of the composite is the column
`e j` of the matrix composed with `φ j`. -/
@[simp]
theorem comp_comono_apply (F : K ⟶ M) (e : N.ι → M.ι) (φ : ∀ j, M.X (e j) ⟶ N.X j) (k : K.ι)
    (j : N.ι) : (F ≫ comono e φ) k j = F k (e j) ≫ φ j := by
  rw [comp_apply, Finset.sum_eq_single (e j)]
  · rw [comono_apply_self]
  · intro i _ hi
    rw [comono_apply_of_ne e φ (Ne.symm hi), Limits.comp_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Two comonomial morphisms are equal when their index maps agree and their components agree
along the identification of the sources. -/
theorem comono_congr {e e' : N.ι → M.ι} {φ : ∀ j, M.X (e j) ⟶ N.X j}
    {φ' : ∀ j, M.X (e' j) ⟶ N.X j}
    (h : ∀ j, ∃ hj : e j = e' j, eqToHom (congrArg M.X hj.symm) ≫ φ j = φ' j) :
    comono e φ = comono e' φ' := by
  obtain rfl : e = e' := funext fun j => (h j).1
  have hφ : φ = φ' := funext fun j => by
    obtain ⟨_, hj⟩ := h j
    simpa using hj
  rw [hφ]

/-- The identity is the comonomial morphism of the identity map and the identity morphisms. -/
theorem id_eq_comono (M : Mat_ C) : 𝟙 M = comono (M := M) (N := M) id fun i => 𝟙 (M.X i) := by
  classical
  ext i j
  by_cases h : j = i
  · subst h
    rw [id_apply_self]
    exact (comono_apply_self (M := M) (N := M) id (fun i => 𝟙 (M.X i)) j).symm
  · rw [id_apply_of_ne _ _ _ (Ne.symm h), comono_apply_of_ne _ _ h]

/-- The composite of two comonomial morphisms is the comonomial morphism of the composite index
map and the composite components. -/
theorem comono_comp_comono (e : N.ι → M.ι) (φ : ∀ j, M.X (e j) ⟶ N.X j) (e' : K.ι → N.ι)
    (φ' : ∀ k, N.X (e' k) ⟶ K.X k) :
    comono e φ ≫ comono e' φ' = comono (M := M) (N := K) (e ∘ e') fun k => φ (e' k) ≫ φ' k := by
  ext i k
  rw [comp_comono_apply]
  by_cases h : e (e' k) = i
  · subst h
    rw [comono_apply_self]
    exact (comono_apply_self (M := M) (N := K) (e ∘ e') (fun k => φ (e' k) ≫ φ' k) k).symm
  · rw [comono_apply_of_ne _ _ h, Limits.zero_comp]
    exact (comono_apply_of_ne (M := M) (N := K) (e ∘ e') _ h).symm

/-- A monomial morphism followed by a comonomial morphism: the entry at `(i, k)` is the
composite of the two components when the index maps agree there. -/
theorem mono_comp_comono_apply_of_eq (e : M.ι → N.ι) (φ : ∀ i, M.X i ⟶ N.X (e i)) (e' : K.ι → N.ι)
    (φ' : ∀ k, N.X (e' k) ⟶ K.X k) {i : M.ι} {k : K.ι} (h : e i = e' k) :
    (mono e φ ≫ comono e' φ') i k = φ i ≫ eqToHom (congrArg N.X h) ≫ φ' k := by
  rw [mono_comp_apply]
  have key : ∀ (j : N.ι) (hj : j = e' k),
      comono e' φ' j k = eqToHom (congrArg N.X hj) ≫ φ' k := by
    intro j hj
    subst hj
    simp
  rw [key _ h]

/-- A monomial morphism followed by a comonomial morphism: the entry at `(i, k)` vanishes when
the index maps differ there. -/
theorem mono_comp_comono_apply_of_ne (e : M.ι → N.ι) (φ : ∀ i, M.X i ⟶ N.X (e i)) (e' : K.ι → N.ι)
    (φ' : ∀ k, N.X (e' k) ⟶ K.X k) {i : M.ι} {k : K.ι} (h : e i ≠ e' k) :
    (mono e φ ≫ comono e' φ') i k = 0 := by
  rw [mono_comp_apply, comono_apply_of_ne _ _ (Ne.symm h), Limits.comp_zero]

/-- A monomial morphism with the identity index map is comonomial. -/
theorem mono_id_eq_comono_id (φ : ∀ i, M.X i ⟶ M.X i) :
    mono (M := M) (N := M) id φ = comono (M := M) (N := M) id φ := by
  ext i j
  by_cases h : i = j
  · subst h
    exact (mono_apply_self (M := M) (N := M) id φ i).trans
      (comono_apply_self (M := M) (N := M) id φ i).symm
  · rw [mono_apply_of_ne _ _ h, comono_apply_of_ne _ _ (Ne.symm h)]

/-- The entries of a sum of matrices. -/
theorem finsetSum_apply {J : Type*} (s : Finset J) (f : J → (M ⟶ N)) (i : M.ι) (j : N.ι) :
    (∑ c ∈ s, f c) i j = ∑ c ∈ s, f c i j := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- The inclusion of a member of a family: the monomial morphism from the one-member family of
`M.X i` to `M`. -/
noncomputable def memberIncl (M : Mat_ C) (i : M.ι) : (⟨PUnit, fun _ => M.X i⟩ : Mat_ C) ⟶ M :=
  mono (M := ⟨PUnit, fun _ => M.X i⟩) (N := M) (fun _ => i) fun _ => 𝟙 (M.X i)

/-- The projection to a member of a family: the comonomial morphism from `M` to the one-member
family of `M.X i`. -/
noncomputable def memberProj (M : Mat_ C) (i : M.ι) : M ⟶ (⟨PUnit, fun _ => M.X i⟩ : Mat_ C) :=
  comono (M := M) (N := ⟨PUnit, fun _ => M.X i⟩) (fun _ => i) fun _ => 𝟙 (M.X i)

/-- The inclusion of a member followed by the projection to it is the identity. -/
theorem memberIncl_memberProj (M : Mat_ C) (i : M.ι) : memberIncl M i ≫ memberProj M i = 𝟙 _ := by
  ext a b
  obtain ⟨⟩ := a
  obtain ⟨⟩ := b
  rw [memberIncl, mono_comp_apply, memberProj, Category.id_comp]
  exact (comono_apply_self (M := M) (N := ⟨PUnit, fun _ => M.X i⟩) (fun _ => i)
    (fun _ => 𝟙 (M.X i)) PUnit.unit).trans
    (id_apply_self (⟨PUnit, fun _ => M.X i⟩ : Mat_ C) PUnit.unit).symm

/-- The inclusion of a member followed by the projection to another member vanishes. -/
theorem memberIncl_memberProj_of_ne (M : Mat_ C) {i j : M.ι} (h : i ≠ j) : memberIncl M i ≫ memberProj M j = 0 := by
  ext a b
  rw [memberIncl, mono_comp_apply, memberProj, Category.id_comp]
  exact comono_apply_of_ne (M := M) (N := ⟨PUnit, fun _ => M.X j⟩) _ _ (Ne.symm h)

/-- A family is the direct sum of its members: the projections followed by the inclusions add
up to the identity. -/
theorem sum_memberProj_memberIncl (M : Mat_ C) : ∑ i, memberProj M i ≫ memberIncl M i = 𝟙 M := by
  ext a b
  rw [finsetSum_apply, Finset.sum_eq_single a]
  · rw [comp_apply, Finset.sum_eq_single PUnit.unit]
    · rw [memberProj]
      erw [comono_apply_self (M := M) (N := ⟨PUnit, fun _ => M.X a⟩) (fun _ => a)
        (fun _ => 𝟙 (M.X a)) PUnit.unit]
      rw [Category.id_comp, memberIncl]
      by_cases h : a = b
      · subst h
        rw [id_apply_self]
        exact mono_apply_self (M := ⟨PUnit, fun _ => M.X a⟩) (N := M) (fun _ => a)
          (fun _ => 𝟙 (M.X a)) PUnit.unit
      · rw [id_apply_of_ne _ _ _ h]
        exact mono_apply_of_ne (M := ⟨PUnit, fun _ => M.X a⟩) (N := M) _ _ h
    · intro c _ hc
      exact absurd (Subsingleton.elim c PUnit.unit) hc
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    rw [comp_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [memberProj, comono_apply_of_ne (M := M) (N := ⟨PUnit, fun _ => M.X i⟩) _ _ hi,
      Limits.zero_comp]
  · intro h
    exact absurd (Finset.mem_univ _) h

end

end CategoryTheory.Mat_

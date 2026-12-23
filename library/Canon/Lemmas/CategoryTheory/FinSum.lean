/-
The completion of a linear category under finite direct sums, on finite lists of objects.
-/
import Canon.Lemmas.TensorCat.MatCompletion
import Mathlib.Algebra.BigOperators.Fin

/-!
# Finite formal sums of objects

For a preadditive category `A`, `CategoryTheory.FinSum A` is the category of finite lists of
objects of `A` with matrices of morphisms.  It is equivalent to Mathlib's `Mat_ A`; its objects
stay in the universe of the objects of `A`.

An additive functor `F : A ⥤ E` to a category with finite biproducts extends to
`FinSum.lift F : FinSum A ⥤ E`, chosen so that its value at a one-member list `[a]` is `F a`
itself.  Hence `FinSum.embedding A ⋙ FinSum.lift F = F` is an equality of functors
(`FinSum.embedding_comp_lift`).
-/

open CategoryTheory CategoryTheory.Limits

universe w v v' u u'

namespace CategoryTheory

/-- A finite list of objects of `A`, to be read as their formal direct sum. -/
structure FinSum (A : Type u) where
  /-- The number of summands. -/
  length : ℕ
  /-- The summands. -/
  X : Fin length → A

namespace FinSum

variable {A : Type u}

/-- The one-member list `[a]`. -/
abbrev single (a : A) : FinSum A := ⟨1, fun _ => a⟩

variable [Category.{v} A] [Preadditive A]

/-- The object of `Mat_ A` with the same summands. -/
abbrev toMat (M : FinSum A) : Mat_ A := ⟨Fin M.length, M.X⟩

/-- The morphisms between two lists are the matrices between their summands. -/
noncomputable instance category : Category.{v} (FinSum A) where
  Hom M N := M.toMat ⟶ N.toMat
  id M := 𝟙 M.toMat
  comp f g := f ≫ g
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc

/-- Two morphisms are equal when their entries are. -/
@[ext]
theorem hom_ext {M N : FinSum A} {f g : M ⟶ N}
    (h : ∀ (i : Fin M.length) (j : Fin N.length), f i j = g i j) : f = g :=
  Mat_.hom_ext f g h

theorem id_apply_self (M : FinSum A) (i : Fin M.length) : (𝟙 M : M ⟶ M) i i = 𝟙 _ :=
  Mat_.id_apply_self M.toMat i

theorem id_apply_of_ne (M : FinSum A) {i j : Fin M.length} (h : i ≠ j) :
    (𝟙 M : M ⟶ M) i j = 0 :=
  Mat_.id_apply_of_ne M.toMat i j h

noncomputable instance preadditive : Preadditive (FinSum A) where
  homGroup M N := inferInstanceAs (AddCommGroup (M.toMat ⟶ N.toMat))
  add_comp M N P := Preadditive.add_comp M.toMat N.toMat P.toMat
  comp_add M N P := Preadditive.comp_add M.toMat N.toMat P.toMat

section Linear

attribute [local instance] TensorCat.matCompletionLinear

variable {k : Type w} [CommRing k] [Linear k A]

/-- Scalars act on each entry of a matrix. -/
noncomputable instance linear : Linear k (FinSum A) where
  homModule M N := inferInstanceAs (Module k (M.toMat ⟶ N.toMat))
  smul_comp M N P := Linear.smul_comp M.toMat N.toMat P.toMat
  comp_smul M N P := Linear.comp_smul M.toMat N.toMat P.toMat

/-- Sums of matrices are taken entrywise. -/
theorem sum_apply {ι : Type*} (s : Finset ι) {M N : FinSum A} (f : ι → (M ⟶ N))
    (i : Fin M.length) (j : Fin N.length) : (∑ l ∈ s, f l) i j = ∑ l ∈ s, f l i j := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

end Linear

variable (A)

/-- The comparison with `Mat_ A`. -/
noncomputable def toMatFunctor : FinSum A ⥤ Mat_ A where
  obj := toMat
  map f := f

instance toMatFunctor_additive : (toMatFunctor A).Additive where

instance toMatFunctor_full : (toMatFunctor A).Full where
  map_surjective f := ⟨f, rfl⟩

instance toMatFunctor_faithful : (toMatFunctor A).Faithful where
  map_injective h := h

instance toMatFunctor_essSurj : (toMatFunctor A).EssSurj where
  mem_essImage M := by
    obtain ⟨n, a, b, ⟨hb⟩, ⟨e⟩⟩ := TensorCat.exists_bicone_embedding M
    exact ⟨⟨n, a⟩, ⟨Mat_.isoBiproductEmbedding _ ≪≫
      (biproduct.uniqueUpToIso _ hb).symm ≪≫ e⟩⟩

instance toMatFunctor_isEquivalence : (toMatFunctor A).IsEquivalence where

instance hasFiniteBiproducts : HasFiniteBiproducts (FinSum A) :=
  TensorCat.hasFiniteBiproducts_of_equivalence (toMatFunctor A).asEquivalence.symm

/-- An object as a one-member list. -/
noncomputable def embedding : A ⥤ FinSum A where
  obj := single
  map f := fun _ _ => f
  map_id a := by
    ext i j
    obtain rfl : i = j := @Subsingleton.elim (Fin 1) _ i j
    exact (id_apply_self (single a) i).symm
  map_comp f g := by
    ext i j
    exact (Finset.sum_singleton (fun _ : Fin 1 => f ≫ g) 0).symm

instance embedding_additive : (embedding A).Additive where

instance embedding_linear {k : Type w} [CommRing k] [Linear k A] :
    (embedding A).Linear k where

instance embedding_full : (embedding A).Full where
  map_surjective {a b} m := ⟨m (0 : Fin 1) (0 : Fin 1), by
    ext i j
    obtain rfl : i = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ i 0
    obtain rfl : j = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ j 0
    rfl⟩

instance embedding_faithful : (embedding A).Faithful where
  map_injective h := congrFun (congrFun h (0 : Fin 1)) (0 : Fin 1)

variable {A}

/-- The list is the direct sum of its one-member sublists. -/
theorem exists_bicone_single (M : FinSum A) :
    ∃ b : Bicone fun i => (embedding A).obj (M.X i),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ M) := by
  let π : ∀ i, M ⟶ (embedding A).obj (M.X i) := fun i j _ => (𝟙 M : M ⟶ M) j i
  let ι : ∀ i, (embedding A).obj (M.X i) ⟶ M := fun i _ j => (𝟙 M : M ⟶ M) i j
  have hιπ : ∀ i i' : Fin M.length,
      ι i ≫ π i' = if h : i = i' then eqToHom (by rw [h]) else 0 := by
    intro i i'
    ext a b
    have h : (ι i ≫ π i') a b = (𝟙 M ≫ 𝟙 M : M ⟶ M) i i' := rfl
    rw [h, Category.id_comp]
    by_cases hii : i = i'
    · subst hii
      obtain rfl : a = b := @Subsingleton.elim (Fin 1) _ a b
      rw [dif_pos rfl, id_apply_self]
      exact (id_apply_self (single (M.X i)) a).symm
    · rw [dif_neg hii, id_apply_of_ne M hii]
      rfl
  refine ⟨{ pt := M, π := π, ι := ι, ι_π := by convert hιπ },
    ⟨isBilimitOfTotal _ ?_⟩, ⟨Iso.refl _⟩⟩
  change ∑ i, π i ≫ ι i = 𝟙 M
  ext a b
  rw [sum_apply]
  have hterm : ∀ i, (π i ≫ ι i) a b = (𝟙 M : M ⟶ M) a i ≫ (𝟙 M : M ⟶ M) i b := fun i =>
    Finset.sum_singleton (fun _ : Fin 1 => (𝟙 M : M ⟶ M) a i ≫ (𝟙 M : M ⟶ M) i b) 0
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  exact congrFun (congrFun (Category.id_comp (𝟙 M)) a) b

/-- The identity of a list is a finite sum of morphisms through one-member lists. -/
theorem exists_sum_eq_id (M : FinSum A) :
    ∃ (p : ∀ i, M ⟶ (embedding A).obj (M.X i)) (s : ∀ i, (embedding A).obj (M.X i) ⟶ M),
      ∑ i, p i ≫ s i = 𝟙 M := by
  obtain ⟨b, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_single M
  refine ⟨fun i => e.inv ≫ b.π i, fun i => b.ι i ≫ e.hom, ?_⟩
  have h := congrArg (fun t => e.inv ≫ t ≫ e.hom) (IsBilimit.total hb)
  simpa [Preadditive.sum_comp, Preadditive.comp_sum] using h

section Lift

variable {E : Type u'} [Category.{v'} E] [Preadditive E] [HasFiniteBiproducts E]
  (F : A ⥤ E)

/-- The values of the extension: a one-member list goes to the value of its member, any other
list to a direct sum. -/
noncomputable def liftObj : FinSum A → E
  | ⟨1, X⟩ => F.obj (X 0)
  | ⟨n, X⟩ => ⨁ fun i : Fin n => F.obj (X i)

/-- The comparison of `liftObj` with the direct sum of the values. -/
noncomputable def liftObjIso :
    ∀ M : FinSum A, (⨁ fun i => F.obj (M.X i)) ≅ liftObj F M
  | ⟨1, X⟩ => biproductUniqueIso fun i => F.obj (X i)
  | ⟨0, _⟩ => Iso.refl _
  | ⟨_ + 2, _⟩ => Iso.refl _

variable [F.Additive]

/-- The action of the extension on morphisms, before the comparison with `liftObj`. -/
noncomputable def sumMap {M N : FinSum A} (f : M ⟶ N) :
    (⨁ fun i => F.obj (M.X i)) ⟶ ⨁ fun j => F.obj (N.X j) :=
  biproduct.matrix fun i j => F.map (f i j)

theorem sumMap_id (M : FinSum A) : sumMap F (𝟙 M) = 𝟙 _ := by
  ext i j
  by_cases h : j = i
  · subst h
    simp [sumMap, id_apply_self]
  · simp [sumMap, h, id_apply_of_ne]

theorem sumMap_comp {M N P : FinSum A} (f : M ⟶ N) (g : N ⟶ P) :
    sumMap F (f ≫ g) = sumMap F f ≫ sumMap F g := by
  ext i j
  have h : ((f ≫ g) j i) = ∑ l, f j l ≫ g l i := rfl
  simp [sumMap, h, biproduct.lift_desc, Functor.map_sum]

/-- The extension of an additive functor to the lists, equal to the functor on one-member
lists. -/
noncomputable def lift : FinSum A ⥤ E where
  obj := liftObj F
  map {M N} f := (liftObjIso F M).inv ≫ sumMap F f ≫ (liftObjIso F N).hom
  map_id M := by simp [sumMap_id]
  map_comp f g := by simp [sumMap_comp]

instance lift_additive : (lift F).Additive where
  map_add {M N f g} := by
    have h : sumMap F (f + g) = sumMap F f + sumMap F g := by
      ext i j
      have h' : (f + g) j i = f j i + g j i := rfl
      simp [sumMap, h']
    simp [lift, h]
    rfl

instance lift_linear {k : Type w} [CommRing k] [Linear k A] [Linear k E] [F.Linear k] :
    (lift F).Linear k where
  map_smul {M N} f r := by
    have h : sumMap F (r • f) = r • sumMap F f := by
      ext i j
      have h' : (r • f) j i = r • f j i := rfl
      simp [sumMap, h']
    simp [lift, h]
    rfl

/-- The extension restricts to the functor itself. -/
theorem embedding_comp_lift : embedding A ⋙ lift F = F := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change (biproductUniqueIso fun _ : Fin 1 => F.obj a).inv ≫
    biproduct.matrix (fun _ _ : Fin 1 => F.map f) ≫
      (biproductUniqueIso fun _ : Fin 1 => F.obj b).hom = F.map f
  have hhom : ∀ a : A, (biproductUniqueIso fun _ : Fin 1 => F.obj a).hom =
      biproduct.π (fun _ : Fin 1 => F.obj a) 0 := fun a => by
    refine biproduct.hom_ext' _ _ fun i => ?_
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [biproduct.ι_π_self]
    exact biproduct.ι_desc _ _
  have hinv : (biproductUniqueIso fun _ : Fin 1 => F.obj a).inv =
      biproduct.ι (fun _ : Fin 1 => F.obj a) 0 := by
    refine biproduct.hom_ext _ _ fun i => ?_
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [biproduct.ι_π_self]
    exact biproduct.lift_π _ _
  rw [hhom, hinv, biproduct.matrix_π, biproduct.ι_desc]

end Lift

end FinSum

end CategoryTheory

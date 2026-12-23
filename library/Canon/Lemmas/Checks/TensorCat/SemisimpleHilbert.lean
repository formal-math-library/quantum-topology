/-
Semisimple C*-categories are direct sums of copies of the category of Hilbert spaces.
-/
import Canon.Lemmas.Checks.TensorCat.HilbertSum
import Canon.Lemmas.Semisimple.Multiplicity
import Canon.Lemmas.TensorCat.CStar.Decomposition
import Canon.Lemmas.TensorCat.Equivalence.Linear
import Canon.TensorCat.UnitaryModule

/-!
# Semisimple C*-categories as direct sums of categories of Hilbert spaces

A dagger category over `ℂ` is a semisimple C*-category exactly when it is equivalent, by a linear
functor that commutes with the daggers, to a direct sum of copies of the category of
finite-dimensional Hilbert spaces.  The functor sends an object to its spaces of morphisms from
the simple objects, with the inner product `⟨f, g⟩ 𝟙 = f† ∘ g`.

## Main results

* `Checks.toHilbSum`: the functor from a semisimple C*-category to a direct sum of copies of the
  category of Hilbert spaces.
* `Checks.isSemisimpleCStarCategory_iff_hilbSum`: the equivalence of the two descriptions.
-/

open CategoryTheory CategoryTheory.Limits TensorCat DaggerCategory

noncomputable section

universe v u

namespace Checks

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]

section Functor

variable [IsLocallyFinite ℂ C] [IsCStarCat C]

/-- A chosen orthonormal basis of the morphisms from a simple object to `X`. -/
def homBasis (X : C) (i : SimpleClass C) : Fin (Module.finrank ℂ (i.out ⟶ X)) → (i.out ⟶ X) :=
  (exists_orthonormal_hom i.out X).choose

/-- The basis is orthonormal. -/
theorem homBasis_comp_dagger (X : C) (i : SimpleClass C) (a b) :
    homBasis X i a ≫ dagger (homBasis X i b) = if a = b then 𝟙 i.out else 0 :=
  (exists_orthonormal_hom i.out X).choose_spec.1 a b

/-- Every morphism from the simple object is the sum of its components. -/
theorem sum_daggerInner_smul (X : C) (i : SimpleClass C) (u : i.out ⟶ X) :
    ∑ a, daggerInner u (homBasis X i a) • homBasis X i a = u := by
  conv_rhs => rw [← (exists_orthonormal_hom i.out X).choose_spec.2.1 u]
  refine Finset.sum_congr rfl fun a _ => ?_
  show _ = (u ≫ dagger (homBasis X i a)) ≫ homBasis X i a
  rw [comp_dagger_eq_daggerInner_smul, Linear.smul_comp, Category.id_comp]

/-- The inner products of the basis. -/
theorem daggerInner_homBasis (X : C) (i : SimpleClass C) (a b) :
    daggerInner (homBasis X i a) (homBasis X i b) = if a = b then 1 else 0 := by
  refine smul_id_injective ℂ (id_nonzero i.out) ?_
  show _ • 𝟙 i.out = _ • 𝟙 i.out
  rw [← comp_dagger_eq_daggerInner_smul, homBasis_comp_dagger]
  split_ifs
  · rw [one_smul]
  · rw [zero_smul]

/-- The matrix of the composition with `f` on the morphisms from a simple object. -/
def homMatrix {X Y : C} (f : X ⟶ Y) (i : SimpleClass C) :
    Matrix (Fin (Module.finrank ℂ (i.out ⟶ Y))) (Fin (Module.finrank ℂ (i.out ⟶ X))) ℂ :=
  .of fun b a => daggerInner (homBasis X i a ≫ f) (homBasis Y i b)

theorem homMatrix_id (X : C) (i : SimpleClass C) : homMatrix (𝟙 X) i = 1 := by
  ext a b
  rw [homMatrix, Matrix.of_apply, Category.comp_id, daggerInner_homBasis, Matrix.one_apply]
  exact if_congr eq_comm rfl rfl

theorem homMatrix_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (i : SimpleClass C) :
    homMatrix (f ≫ g) i = homMatrix g i * homMatrix f i := by
  ext c a
  rw [Matrix.mul_apply, homMatrix, Matrix.of_apply, ← Category.assoc,
    ← sum_daggerInner_smul Y i (homBasis X i a ≫ f), Preadditive.sum_comp, daggerInner_sum_left]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Linear.smul_comp, daggerInner_smul_left, mul_comm]
  rfl

theorem homMatrix_dagger {X Y : C} (f : X ⟶ Y) (i : SimpleClass C) :
    homMatrix (dagger f) i = (homMatrix f i).conjTranspose := by
  ext a b
  rw [Matrix.conjTranspose_apply]
  show daggerInner (homBasis Y i b ≫ dagger f) (homBasis X i a) =
    starRingEnd ℂ (daggerInner (homBasis X i a ≫ f) (homBasis Y i b))
  rw [conj_daggerInner, daggerInner_comp_left, dagger_dagger]

theorem homMatrix_add {X Y : C} (f g : X ⟶ Y) (i : SimpleClass C) :
    homMatrix (f + g) i = homMatrix f i + homMatrix g i := by
  ext b a
  show daggerInner (homBasis X i a ≫ (f + g)) (homBasis Y i b) = _
  rw [Preadditive.comp_add, daggerInner_add_left]
  rfl

theorem homMatrix_smul {X Y : C} (c : ℂ) (f : X ⟶ Y) (i : SimpleClass C) :
    homMatrix (c • f) i = c • homMatrix f i := by
  ext b a
  show daggerInner (homBasis X i a ≫ (c • f)) (homBasis Y i b) = _
  rw [Linear.comp_smul, daggerInner_smul_left]
  rfl

variable [IsSemisimple C]

/-- A simple object has non-zero morphisms to `X` for finitely many classes only. -/
theorem finite_setOf_finrank_ne_zero (X : C) :
    {i : SimpleClass C | Module.finrank ℂ (i.out ⟶ X) ≠ 0}.Finite := by
  obtain ⟨d⟩ := nonempty_isometricDecomposition X
  refine (Set.finite_range d.cls).subset fun i hi => ?_
  by_contra h
  refine hi ?_
  rw [← d.card_cls i]
  have : IsEmpty {a : d.J // d.cls a = i} := ⟨fun a => h ⟨a.1, a.2⟩⟩
  exact Nat.card_of_isEmpty

variable (C) in
/-- The functor that sends an object to its spaces of morphisms from the simple objects, written in
orthonormal bases. -/
def toHilbSum : C ⥤ HilbSum (SimpleClass C) where
  obj X :=
    { space := fun i => ⟨EuclideanSpace ℂ (Fin (Module.finrank ℂ (i.out ⟶ X)))⟩
      finite_nontrivial := (finite_setOf_finrank_ne_zero X).subset fun i hi h => by
        have : IsEmpty (Fin (Module.finrank ℂ (i.out ⟶ X))) := by rw [h]; infer_instance
        have : Nontrivial (EuclideanSpace ℂ (Fin (Module.finrank ℂ (i.out ⟶ X)))) := hi
        exact false_of_nontrivial_of_subsingleton
          (EuclideanSpace ℂ (Fin (Module.finrank ℂ (i.out ⟶ X)))) }
  map f i := Matrix.toEuclideanLin (homMatrix f i)
  map_id X := funext fun i => by
    rw [homMatrix_id]
    exact Matrix.toLpLin_one 2
  map_comp f g := funext fun i => by
    rw [homMatrix_comp]
    exact Matrix.toLpLin_mul_same 2 _ _

instance : (toHilbSum C).Additive where
  map_add {_ _ f g} := funext fun i =>
    (congrArg Matrix.toEuclideanLin (homMatrix_add f g i)).trans (map_add _ _ _)

instance : (toHilbSum C).Linear ℂ where
  map_smul f c := funext fun i =>
    (congrArg Matrix.toEuclideanLin (homMatrix_smul c f i)).trans (map_smul _ _ _)

/-- The functor commutes with the daggers. -/
theorem isDaggerFunctor_toHilbSum : IsDaggerFunctor (toHilbSum C) := fun _ _ f =>
  funext fun i => (congrArg Matrix.toEuclideanLin (homMatrix_dagger f i)).trans
    (Matrix.toEuclideanLin_conjTranspose_eq_adjoint _)

instance : (toHilbSum C).Faithful where
  map_injective {X Y f g} h := by
    obtain ⟨d⟩ := nonempty_isometricDecomposition X
    refine d.hom_ext fun a => ?_
    have h1 : homMatrix f (d.cls a) = homMatrix g (d.cls a) :=
      Matrix.toEuclideanLin.injective (congrFun h (d.cls a))
    have h2 : ∀ b, homBasis X (d.cls a) b ≫ f = homBasis X (d.cls a) b ≫ g := fun b => by
      rw [← sum_daggerInner_smul Y _ (homBasis X (d.cls a) b ≫ f),
        ← sum_daggerInner_smul Y _ (homBasis X (d.cls a) b ≫ g)]
      exact Finset.sum_congr rfl fun c _ => congrArg (· • _) (congrFun (congrFun h1 c) b)
    rw [← sum_daggerInner_smul X _ (d.v a), Preadditive.sum_comp, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun b _ => by rw [Linear.smul_comp, Linear.smul_comp, h2]

instance : (toHilbSum C).Full where
  map_surjective {X Y} g := by
    let A (i : SimpleClass C) : Matrix (Fin (Module.finrank ℂ (i.out ⟶ Y)))
      (Fin (Module.finrank ℂ (i.out ⟶ X))) ℂ := Matrix.toEuclideanLin.symm (g i)
    let f : X ⟶ Y := ∑ i ∈ (finite_setOf_finrank_ne_zero X).toFinset, ∑ a, ∑ b,
      A i b a • (dagger (homBasis X i a) ≫ homBasis Y i b)
    have hf : ∀ (j : SimpleClass C) (a),
        homBasis X j a ≫ f = ∑ b, A j b a • homBasis Y j b := fun j a => by
      have hj : j ∈ (finite_setOf_finrank_ne_zero X).toFinset :=
        (Set.Finite.mem_toFinset _).2 fun h => (Fin.cast h a).elim0
      rw [Preadditive.comp_sum, Finset.sum_eq_single_of_mem j hj fun i _ hij => ?_]
      · rw [Preadditive.comp_sum,
          Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun c _ hc => ?_]
        · rw [Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Linear.comp_smul, ← Category.assoc, homBasis_comp_dagger, if_pos rfl,
            Category.id_comp]
        · rw [Preadditive.comp_sum]
          refine Finset.sum_eq_zero fun b _ => ?_
          rw [Linear.comp_smul, ← Category.assoc, homBasis_comp_dagger, if_neg hc.symm, zero_comp,
            smul_zero]
      · rw [Preadditive.comp_sum]
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [Preadditive.comp_sum]
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [Linear.comp_smul, ← Category.assoc, SimpleClass.hom_out_eq_zero_of_ne hij.symm
          (homBasis X j a ≫ dagger (homBasis X i c)), zero_comp, smul_zero]
    refine ⟨f, funext fun j => ?_⟩
    refine (congrArg Matrix.toEuclideanLin (?_ : homMatrix f j = A j)).trans
      (LinearEquiv.apply_symm_apply _ _)
    ext b a
    show daggerInner (homBasis X j a ≫ f) (homBasis Y j b) = _
    rw [hf, daggerInner_sum_left,
      Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun c _ hc => ?_]
    · rw [daggerInner_smul_left, daggerInner_homBasis, if_pos rfl, mul_one]
    · rw [daggerInner_smul_left, daggerInner_homBasis, if_neg hc, mul_zero]

omit [DaggerCategory C] [IsCStarCat C] [IsSemisimple C] in
/-- Every family of multiplicities, almost all zero, is that of an object. -/
theorem exists_finrank_eq [HasFiniteBiproducts C] (m : SimpleClass C → ℕ)
    (hm : {i | m i ≠ 0}.Finite) : ∃ X : C, ∀ i, Module.finrank ℂ (i.out ⟶ X) = m i := by
  classical
  have := hm.to_subtype
  have : HasKernels C := IsLocallyFinite.hasKernels ℂ C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := ℂ) X Y
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ i : {i | m i ≠ 0}, Fin (m i))
  refine ⟨⨁ fun k : Fin n => (e.symm k).1.1.out, fun i => ?_⟩
  rw [Semisimple.finrank_hom_biproduct (k := ℂ)]
  have h : ∀ k, Nonempty (i.out ≅ (e.symm k).1.1.out) ↔ (e.symm k).1.1 = i := fun k =>
    ⟨fun h => (SimpleClass.eq_of_nonempty_out_iso h).symm, fun h => by rw [h]; exact ⟨Iso.refl _⟩⟩
  by_cases hi : m i = 0
  · rw [hi, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun k _ hk => (e.symm k).1.2 ((h k).1 hk ▸ hi)
  · let f : Fin (m i) → Fin n := fun a => e ⟨⟨i, hi⟩, a⟩
    have hf : Function.Injective f := fun a b hab => by simpa using e.injective hab
    have himage : (Finset.univ.filter fun k => Nonempty (i.out ≅ (e.symm k).1.1.out)) =
        Finset.univ.image f := by
      ext k
      rw [Finset.mem_filter, Finset.mem_image, h]
      refine ⟨fun hk => ?_, ?_⟩
      · obtain ⟨⟨⟨j, hj⟩, a⟩, rfl⟩ := e.surjective k
        obtain rfl : j = i := by simpa using hk.2
        exact ⟨a, Finset.mem_univ a, rfl⟩
      · rintro ⟨a, -, rfl⟩
        exact ⟨Finset.mem_univ _, by simp [f]⟩
    rw [himage, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

/-- Every object of the direct sum is unitarily isomorphic to an object in the image. -/
theorem exists_unitary_toHilbSum [HasFiniteBiproducts C] (H : HilbSum (SimpleClass C)) :
    ∃ (X : C) (e : (toHilbSum C).obj X ≅ H), dagger e.hom = e.inv := by
  obtain ⟨X, hX⟩ := exists_finrank_eq (C := C) (fun i => Module.finrank ℂ (H.space i).space)
    (H.finite_nontrivial.subset fun i hi =>
      Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hi))
  let U (i : SimpleClass C) :
      EuclideanSpace ℂ (Fin (Module.finrank ℂ (i.out ⟶ X))) ≃ₗᵢ[ℂ] (H.space i).space :=
    ((stdOrthonormalBasis ℂ (H.space i).space).reindex (finCongr (hX i).symm)).repr.symm
  refine ⟨X, ⟨fun i => (U i).toLinearEquiv.toLinearMap,
    fun i => (U i).symm.toLinearEquiv.toLinearMap,
    funext fun i => LinearMap.ext (U i).symm_apply_apply,
    funext fun i => LinearMap.ext (U i).apply_symm_apply⟩, funext fun i => ?_⟩
  refine LinearMap.ext fun x => ext_inner_right ℂ fun y => ?_
  refine (LinearMap.adjoint_inner_left (U i).toLinearEquiv.toLinearMap y x).trans ?_
  have h := (U i).inner_map_map ((U i).symm x) y
  rw [(U i).apply_symm_apply] at h
  exact h

end Functor

/-- **Semisimple C*-categories are direct sums of copies of the category of Hilbert spaces.**  A
dagger category over `ℂ` is a semisimple C*-category exactly when some linear functor from it to a
direct sum of copies of the category of finite-dimensional Hilbert spaces is a `*`-equivalence: it
commutes with the daggers, is an equivalence of categories, and every object of the direct sum is
unitarily isomorphic to an object in its image. -/
theorem isSemisimpleCStarCategory_iff_hilbSum : IsSemisimpleCStarCategory C ↔
    ∃ (I : Type u) (F : C ⥤ HilbSum I), (F.Additive ∧ F.Linear ℂ) ∧ F.IsEquivalence ∧
      IsDaggerFunctor F ∧ ∀ H, ∃ (X : C) (e : F.obj X ≅ H), dagger e.hom = e.inv := by
  constructor
  · intro h
    have := IsSemisimpleCStarCategory.isLocallyFinite C
    have := IsSemisimpleCStarCategory.isSemisimple C
    have := IsCStarCategory.isCStarCat C
    have := IsSemisimpleCStarCategory.hasFiniteBiproducts (C := C)
    have : (toHilbSum C).EssSurj := ⟨fun H => by
      obtain ⟨X, e, -⟩ := exists_unitary_toHilbSum H
      exact ⟨X, ⟨e⟩⟩⟩
    exact ⟨_, toHilbSum C, ⟨inferInstance, inferInstance⟩, {}, isDaggerFunctor_toHilbSum,
      exists_unitary_toHilbSum⟩
  · rintro ⟨I, F, ⟨h₁, h₂⟩, _, hF, -⟩
    have : F.asEquivalence.functor.Additive := h₁
    have : F.asEquivalence.functor.Linear ℂ := h₂
    have := HilbSum.isSemisimpleCStarCategory (I := I)
    have := IsSemisimpleCStarCategory.isLocallyFinite (HilbSum I)
    have := IsSemisimpleCStarCategory.isSemisimple (HilbSum I)
    have := (isLocallyFinite_congr ℂ F.asEquivalence).2 ‹_›
    have := (isSemisimple_congr F.asEquivalence).2 ‹_›
    have : IsCStarCat C := by
      refine ⟨fun f h => F.map_injective ?_, fun X Y f => ?_⟩
      · rw [F.map_zero]
        refine HilbSum.eq_zero_of_dagger_comp_self _ ?_
        rw [← hF, ← F.map_comp, h, F.map_zero]
      · obtain ⟨g, hg⟩ := HilbSum.isCStarPositive (F.map f)
        obtain ⟨g, rfl⟩ := F.map_surjective g
        refine ⟨g, F.map_injective ?_⟩
        rw [F.map_comp, F.map_comp, hF, hF, hg]
    exact IsSemisimpleCStarCategory.of_isCStarCat C

end Checks

end

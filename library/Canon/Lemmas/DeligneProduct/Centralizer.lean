import Canon.Lemmas.DeligneProduct.Generation
import Canon.Lemmas.DeligneProduct.Subcategory
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.PremodularFamily
import Canon.Lemmas.TensorCat.SubcategoryCentralizer
import Canon.TensorCat.Deligne

/-!
# A non-degenerate subcategory of a braided fusion category splits off

Let `C` be a braided fusion category over a field `k` whose simple objects have only scalar
endomorphisms, and let `K` be a fusion subcategory of `C`.  If `K` is non-degenerate, the
tensor product functor

`K × C_C(K) ⥤ C`,  `(X, Y) ↦ X ⊗ Y`

on the product of `K` and its centralizer exhibits `C` as the Deligne product of the two.
This is the factorization of Müger's Theorem 4.2 in *On the structure of modular categories*
and of Theorem 3.13 of Drinfeld–Gelaki–Nikshych–Ostrik.  The ambient category need not be
non-degenerate.

* `TensorCat.isDeligneProduct_tensor_centralizer_of_forall`: the factorization, given that the
  unit is the only simple object of `K` that centralizes `K` and that every simple object of
  `C` is a product of an object of `K` and an object of the centralizer.
* `TensorCat.isDeligneProduct_tensor_centralizer`: the factorization for a pre-modular category
  `C` and a fusion subcategory whose block of the S-matrix is invertible.
* `TensorCat.isDeligneProduct_tensor_centralizer_of_encircle`: the factorization for a braided
  fusion category without a ribbon structure, for a fusion subcategory whose matrix of
  normalised loops (the matrix `S̃`) is invertible, together with the resulting bijection
  between the simple objects of `C` and the pairs of simple objects of `K` and of its
  centralizer.

The proofs instantiate the theorems on families of simple objects of
`Canon.Lemmas.DeligneProduct.Generation` on the chosen representatives of the classes of
simple objects.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

universe w v u

namespace TensorCat

section decomposition

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [MonoidalPreadditive C] {I : Type*} {X : I → C}

/-- An object that centralizes every summand of a finite direct sum centralizes the sum. -/
theorem Centralize.of_decomposition {V Z : C} (D : Decomposition X Z)
    (h : ∀ j, Centralize V (X (D.idx j))) : Centralize V Z := by
  change Pivotal.monodromy V Z = 𝟙 (V ⊗ Z)
  calc Pivotal.monodromy V Z = ∑ j, (Pivotal.monodromy V Z ≫ V ◁ D.π j) ≫ V ◁ D.ι j := by
        simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
        rw [← Preadditive.comp_sum, ← whiskerLeft_sum, D.total, MonoidalCategory.whiskerLeft_id,
          Category.comp_id]
    _ = ∑ j, V ◁ D.π j ≫ V ◁ D.ι j := Finset.sum_congr rfl fun j _ => by
        rw [← Pivotal.monodromy_naturality_right,
          show Pivotal.monodromy V (X (D.idx j)) = 𝟙 _ from h j, Category.comp_id]
    _ = 𝟙 (V ⊗ Z) := by
        simp only [← MonoidalCategory.whiskerLeft_comp]
        rw [← whiskerLeft_sum, D.total, MonoidalCategory.whiskerLeft_id]

end decomposition

section fusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- **The factorization of a braided fusion category by a subcategory and its centralizer.**
Let `C` be a braided fusion category over `k` whose simple objects have only scalar
endomorphisms and `K` a fusion subcategory.  If the unit object is, up to isomorphism, the only
simple object of `K` that centralizes `K`, and every simple object of `C` is isomorphic to
`Y ⊗ W` with `Y` in `K` and `W` in the centralizer of `K`, then the functor `(X, Y) ↦ X ⊗ Y` on
the product of `K` and its centralizer exhibits `C` as their Deligne product. -/
theorem isDeligneProduct_tensor_centralizer_of_forall [IsFusion k C]
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (K : ObjectProperty C) [IsThickMonoidal K]
    (hZ : ∀ w : SimpleClass C, K w.out → centralizer K w.out → Nonempty (w.out ≅ 𝟙_ C))
    (hgen : ∀ z : SimpleClass C, ∃ Y W : C, K Y ∧ centralizer K W ∧ Nonempty (z.out ≅ Y ⊗ W)) :
    IsDeligneProduct k ((K.ι.prod (centralizer K).ι) ⋙ tensor C) := by
  have hsimple1 : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  let _ := IsMultitensor.rigidCategory k C
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨e1⟩ : Nonempty ((SimpleClass.mk (𝟙_ C)).out ≅ 𝟙_ C) :=
    SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  have o : HomOrthogonal fun a : SimpleClass C => a.out := SimpleClass.homOrthogonal_out
  have hs : ∀ (i : SimpleClass C) (f : i.out ⟶ i.out), ∃ c : k, f = c • 𝟙 i.out := fun i =>
    hsplit i.out inferInstance
  have hdec : ∀ Z : C, Nonempty (Decomposition (fun a : SimpleClass C => a.out) Z) := fun Z =>
    nonempty_decomposition_out k Z
  refine ⟨Abelian.hasFiniteBiproducts, fun A A' B B' => ?_, fun Z => ?_⟩
  · refine exists_homEquiv_tensor_of_objectProperty o hs SimpleClass.id_out_ne_zero e1 hdec K
      (centralizer K) (fun i hi hi' => ?_) ?_ ?_ A A' B B'
    · obtain ⟨e⟩ := hZ i hi hi'
      exact SimpleClass.eq_of_nonempty_out_iso ⟨e ≪≫ e1.symm⟩
    · intro Y Y' hY hY'
      exact ⟨Y'ᘁ, ⟨inferInstance⟩, ObjectProperty.prop_tensor
        (IsThickMonoidal.prop_rightDual_of_split k K hsplit hY') hY⟩
    · intro Y Y' hY hY'
      exact ⟨Yᘁ, ⟨inferInstance⟩, centralizer_tensor hY' (centralizer_of_exactPairing hY)⟩
  · exact exists_biproduct_tensor_of_objectProperty hdec K (centralizer K) hgen Z

/-- The classes of the simple objects of a fusion subcategory `K` of a fusion category with
split simple objects form a set of indices as in the theorems on families of simple objects:
it contains the class of the unit object, it is closed under duals and under the decomposition
of tensor products, and an object whose double braiding with the representatives of these
classes is trivial lies in the centralizer of `K`. -/
theorem IsThickMonoidal.finset_simpleClass [IsFusion k C]
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (K : ObjectProperty C) [IsThickMonoidal K] (Kf : Finset (SimpleClass C))
    (hKf : ∀ a, a ∈ Kf ↔ K a.out) (X' : SimpleClass C → C)
    [∀ a : SimpleClass C, ExactPairing a.out (X' a)] (one : SimpleClass C)
    (e1 : one.out ≅ 𝟙_ C) (dual : SimpleClass C → SimpleClass C)
    (hdual : ∀ i, Nonempty (X' i ≅ (dual i).out)) :
    one ∈ Kf ∧ (∀ i ∈ Kf, dual i ∈ Kf) ∧
      (∀ y ∈ Kf, ∀ z ∈ Kf, ∃ D : Decomposition (fun a : SimpleClass C => a.out) (y.out ⊗ z.out),
        ∀ j, D.idx j ∈ Kf) ∧
      ∀ W : C, (∀ i ∈ Kf, Pivotal.monodromy W i.out = 𝟙 (W ⊗ i.out)) → centralizer K W := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have hdec : ∀ Z : C, Nonempty (Decomposition (fun a : SimpleClass C => a.out) Z) := fun Z =>
    nonempty_decomposition_out k Z
  refine ⟨(hKf one).mpr (IsThickMonoidal.prop_of_iso K e1.symm K.prop_unit),
    fun i hi => (hKf _).mpr (IsThickMonoidal.prop_of_iso K (hdual i).some
      (IsThickMonoidal.prop_rightDual_of_split k K hsplit (X := i.out) (Y := X' i)
        ((hKf i).mp hi))),
    fun y hy z hz => ⟨(hdec _).some, fun j => (hKf _).mpr
      (K.prop_of_retract ⟨(hdec _).some.ι j, (hdec _).some.π j, (hdec _).some.ι_π j⟩
        (ObjectProperty.prop_tensor ((hKf y).mp hy) ((hKf z).mp hz)))⟩,
    fun W hW Y hY => Centralize.of_decomposition (hdec Y).some fun j => hW _ ((hKf _).mpr
      (K.prop_of_retract ⟨(hdec Y).some.ι j, (hdec Y).some.π j, (hdec Y).some.ι_π j⟩ hY))⟩

/-- **A braided fusion category is the product of a non-degenerate subcategory and its
centralizer.**  Let `C` be a braided fusion category over `k` whose simple objects have only
scalar endomorphisms, with two-sided duals `X' a` of the representatives of the classes of
simple objects, and let `K` be a fusion subcategory, with `Kf` the finite set of the classes
of its simple objects.  Let the loop coloured `i` act on the simple object `v` by the scalar
`m v i`, and let `dR i` be the right dimension of `i`.  If the matrix of the normalised loops
`m v i / dR i` with `v`, `i` in `Kf` is invertible, then the functor `(X, Y) ↦ X ⊗ Y` on the
product of `K` and its centralizer exhibits `C` as their Deligne product, and `(y, w) ↦ y ⊗ w`
induces a bijection from the pairs of a class of simple objects in `K` and a class of simple
objects in the centralizer of `K` onto the classes of simple objects of `C`. -/
theorem isDeligneProduct_tensor_centralizer_of_encircle [IsFusion k C]
    [DecidableEq (SimpleClass C)]
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (K : ObjectProperty C) [IsThickMonoidal K] (Kf : Finset (SimpleClass C))
    (hKf : ∀ a, a ∈ Kf ↔ K a.out) (X' : SimpleClass C → C)
    [∀ a : SimpleClass C, ExactPairing a.out (X' a)]
    [∀ a : SimpleClass C, ExactPairing (X' a) a.out] (m : SimpleClass C → SimpleClass C → k)
    (hm : ∀ v i : SimpleClass C, Pivotal.encircle i.out (X' i) v.out = m v i • 𝟙 v.out)
    (dR : SimpleClass C → k)
    (hdR : ∀ i : SimpleClass C, Pivotal.rightTrace i.out (X' i) (𝟙 i.out) = dR i • 𝟙 (𝟙_ C))
    (hKdet : IsUnit (Matrix.of fun v i : Kf => m v i / dR i).det) :
    IsDeligneProduct k ((K.ι.prod (centralizer K).ι) ⋙ tensor C) ∧
      ∃ φ : {a : SimpleClass C // K a.out} × {a : SimpleClass C // centralizer K a.out} ≃
          SimpleClass C,
        ∀ y w, Nonempty ((φ (y, w)).out ≅ y.1.out ⊗ w.1.out) := by
  classical
  have hsimple1 : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  have hMP := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have hML := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  obtain ⟨e1⟩ : Nonempty ((SimpleClass.mk (𝟙_ C)).out ≅ 𝟙_ C) :=
    SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  obtain ⟨dual, hdual⟩ := SimpleClass.exists_dual_of_split k hsplit X'
  have hdual' : ∀ i, Nonempty (X' i ≅ (dual i).out) := fun i => ⟨(hdual i).some.symm⟩
  obtain ⟨hone, hKdual, hKdec, hcent⟩ := IsThickMonoidal.finset_simpleClass k hsplit K Kf
    hKf X' (SimpleClass.mk (𝟙_ C)) e1 dual hdual'
  have o : HomOrthogonal fun a : SimpleClass C => a.out := by
    obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    exact SimpleClass.homOrthogonal_out
  have hs : ∀ (i : SimpleClass C) (f : i.out ⟶ i.out), ∃ c : k, f = c • 𝟙 i.out := fun i =>
    hsplit i.out inferInstance
  have hdec : ∀ Z : C, Nonempty (Decomposition (fun a : SimpleClass C => a.out) Z) := fun Z =>
    nonempty_decomposition_out k Z
  obtain ⟨hZ, hgen⟩ := Pivotal.exists_iso_tensor_of_isUnit_det_encircle
    (fun a : SimpleClass C => a.out) X' o hs SimpleClass.id_out_ne_zero hdec
    (SimpleClass.mk (𝟙_ C)) e1 dual hdual' Kf hone hKdual hKdec m hm dR hdR hKdet
  refine ⟨isDeligneProduct_tensor_centralizer_of_forall k hsplit K (fun w hw hw' => ?_)
    fun z => ?_, ?_⟩
  · rw [hZ w ((hKf w).mpr hw) fun u hu => hw' _ ((hKf u).mp hu)]
    exact ⟨e1⟩
  · obtain ⟨y, hy, w, hw, he⟩ := hgen z
    exact ⟨y.out, w.out, (hKf y).mp hy, hcent _ hw, he⟩
  · -- the classes of the simple objects of the centralizer of `K`
    let K'f : Finset (SimpleClass C) := Finset.univ.filter fun w =>
      ∀ i ∈ Kf, Pivotal.monodromy w.out i.out = 𝟙 (w.out ⊗ i.out)
    have hK'f : ∀ w, w ∈ K'f ↔
        ∀ i ∈ Kf, Pivotal.monodromy w.out i.out = 𝟙 (w.out ⊗ i.out) := fun w => by simp [K'f]
    have hK'f' : ∀ a, a ∈ K'f ↔ centralizer K a.out := fun a =>
      ⟨fun h => hcent _ ((hK'f a).mp h), fun h => (hK'f a).mpr fun i hi => h _ ((hKf i).mp hi)⟩
    obtain ⟨e, he⟩ := Pivotal.exists_equiv_prod_of_forall_eq_one
      (fun a : SimpleClass C => a.out) X' o hs SimpleClass.id_out_ne_zero (fun y z => hdec _)
      (SimpleClass.mk (𝟙_ C)) e1 dual hdual' Kf hKdual hKdec hZ K'f hK'f hgen
    exact ⟨((Equiv.subtypeEquivRight hKf).symm.prodCongr
      (Equiv.subtypeEquivRight hK'f').symm).trans e, fun y w => he _⟩

end fusion

section premodular

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- **A pre-modular category is the product of a modular subcategory and its centralizer.**
Let `C` be a pre-modular category over `k` whose simple objects have only scalar endomorphisms
and `K` a fusion subcategory, with `Kf` the finite set of the classes of its simple objects.
If the block of the S-matrix of `C` on `Kf` is invertible, then the functor `(X, Y) ↦ X ⊗ Y`
on the product of `K` and its centralizer exhibits `C` as their Deligne product. -/
theorem isDeligneProduct_tensor_centralizer [Fintype (SimpleClass C)]
    [DecidableEq (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)))
    (K : ObjectProperty C) [IsThickMonoidal K] (Kf : Finset (SimpleClass C))
    (hKf : ∀ a, a ∈ Kf ↔ K a.out)
    (hKdet : IsUnit (Matrix.of fun a b : Kf => sMatrix k θ a b).det) :
    IsDeligneProduct k ((K.ι.prod (centralizer K).ι) ⋙ tensor C) := by
  have hF : IsFusion k C := hC.1
  have hsimple1 : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  have hsplit' : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := fun X hX =>
    exists_eq_smul_id_of_surjective_algebraMap (hsplit X hX).2
  have hMP := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have hML := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨tr, htr, hcyc, hptr, hunit, hleft⟩ := exists_cyclicTrace_of_isPremodular k θ hC
  let X : SimpleClass C → C := fun a => a.out
  let X' : SimpleClass C → C := fun a => (a.out)ᘁ
  let _ : ∀ a, ExactPairing (X' a) (X a) := fun a => twistedPairing θ a.out
  let one : SimpleClass C := SimpleClass.mk (𝟙_ C)
  obtain ⟨e1⟩ : Nonempty (X one ≅ 𝟙_ C) := SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  obtain ⟨dual, hdual⟩ := SimpleClass.exists_dual_of_split k hsplit' X'
  have hdual' : ∀ i, Nonempty (X' i ≅ X (dual i)) := fun i => ⟨(hdual i).some.symm⟩
  obtain ⟨hone, hKdual, hKdec, hcent⟩ := IsThickMonoidal.finset_simpleClass k hsplit' K Kf
    hKf X' one e1 dual hdual'
  have o : HomOrthogonal X := by
    obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    exact SimpleClass.homOrthogonal_out
  have hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i) := fun i =>
    hsplit' i.out inferInstance
  have hX : ∀ i, 𝟙 (X i) ≠ 0 := SimpleClass.id_out_ne_zero
  have hKdet' : IsUnit (Matrix.of fun i j : Kf =>
      tr (X i ⊗ X j) (Pivotal.monodromy (X i) (X j))).det := by
    have hM : (Matrix.of fun i j : Kf => tr (X i ⊗ X j) (Pivotal.monodromy (X i) (X j))) =
        Matrix.of fun a b : Kf => sMatrix k θ a b := by
      ext i j
      simp only [Matrix.of_apply]
      rw [htr]
      rfl
    rw [hM]
    exact hKdet
  have hZ := ((Pivotal.isUnit_det_trace_monodromy_finset_iff X X' tr hcyc (fun i => hptr (X i))
    hunit (fun i => hleft (X i)) o hs hX one e1 dual hdual' Kf hone hKdual hKdec).mp hKdet').2
  refine isDeligneProduct_tensor_centralizer_of_forall k hsplit' K (fun w hw hw' => ?_)
    fun z => ?_
  · rw [hZ w ((hKf w).mpr hw) fun u hu => hw' _ ((hKf u).mp hu)]
    exact ⟨e1⟩
  · obtain ⟨y, hy, w, hw, he⟩ := Pivotal.exists_iso_tensor_of_isUnit_det X X' tr hcyc
      (fun i => hptr (X i)) hunit (fun i => hleft (X i)) o hs hX
      (fun y z => nonempty_decomposition_out k _) one e1 dual hdual' Kf hone hKdual hKdec hKdet' z
    exact ⟨X y, X w, (hKf y).mp hy, hcent _ hw, he⟩

end premodular

end TensorCat

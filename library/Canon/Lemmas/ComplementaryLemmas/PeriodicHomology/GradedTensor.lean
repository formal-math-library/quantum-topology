import Canon.Algebra.Module.GradedModule.TensorHom

/-!
# Regrading of tensor products of graded modules

A homomorphism of index monoids changes a graded module into one graded by the second monoid, by
summing over the fibres.  This commutes with tensor products of graded modules.

## Main definitions

* `ComplementaryLemmas.PeriodicHomology.fold`: the regraded functors.
* `ComplementaryLemmas.PeriodicHomology.tensorFunctor`: the tensor product of graded functors.
* `ComplementaryLemmas.PeriodicHomology.foldTensor`: regrading commutes with tensor products.
-/

universe u

open CategoryTheory
open scoped TensorProduct DirectSum

noncomputable section

namespace ComplementaryLemmas.PeriodicHomology

variable {R : Type u} [CommRing R] {T T' : Type*} [Category T] [Category T'] {ι κ : Type}

/-- The functor with value in degree `i` the sum of the functors of the degrees over `i`. -/
def fold (φ : ι → κ) (F : ι → T ⥤ ModuleCat.{u} R) (i : κ) : T ⥤ ModuleCat.{u} R where
  obj X := ModuleCat.of R (⨁ j : {j : ι // φ j = i}, (F j).obj X)
  map f := ModuleCat.ofHom (DirectSum.lmap fun j : {j : ι // φ j = i} => ((F j).map f).hom)
  map_id X := by
    simp only [CategoryTheory.Functor.map_id, ModuleCat.hom_id]
    exact congrArg ModuleCat.ofHom DirectSum.lmap_id
  map_comp f g := by
    simp only [CategoryTheory.Functor.map_comp, ModuleCat.hom_comp]
    exact congrArg ModuleCat.ofHom (DirectSum.lmap_comp _ _)

/-- The maps of the regraded functors on homogeneous elements. -/
theorem fold_map_lof [DecidableEq ι] (φ : ι → κ) (F : ι → T ⥤ ModuleCat.{u} R) {X Y : T}
    (f : X ⟶ Y) {i : κ} (j : {j : ι // φ j = i}) (x : (F j).obj X) :
    ((fold φ F i).map f).hom
        (DirectSum.lof R {j : ι // φ j = i} (fun j => (F j).obj X) j x) =
      DirectSum.lof R {j : ι // φ j = i} (fun j => (F j).obj Y) j (((F j).map f).hom x) :=
  DirectSum.lmap_lof _ _ _

/-- Isomorphic graded functors have isomorphic regradings. -/
def foldIso (φ : ι → κ) {F G : ι → T ⥤ ModuleCat.{u} R} (e : ∀ j, F j ≅ G j) (i : κ) :
    fold φ F i ≅ fold φ G i :=
  NatIso.ofComponents (fun X => (DirectSum.congrLinearEquiv
    fun j : {j : ι // φ j = i} => ((e j).app X).toLinearEquiv).toModuleIso) fun {X Y} f => by
      refine ModuleCat.hom_ext (LinearMap.ext fun x : ⨁ j : {j : ι // φ j = i}, (F j).obj X =>
        DFinsupp.ext fun j => ?_)
      exact congr(ModuleCat.Hom.hom $((e j).hom.naturality f) (x j))

/-- The summand of a degree, when the functors of the other degrees over `i` vanish. -/
def foldSingle [DecidableEq ι] (φ : ι → κ) (F : ι → T ⥤ ModuleCat.{u} R) {i : κ}
    (j₀ : {j : ι // φ j = i}) (h : ∀ j : {j : ι // φ j = i}, j ≠ j₀ → ∀ X, Limits.IsZero
      ((F j).obj X)) : F j₀ ≅ fold φ F i :=
  NatIso.ofComponents (fun X =>
    have h₀ (j : {j : ι // φ j = i}) (x : (F j).obj X) := DirectSum.component.lof_self R
      (M := fun j : {j : ι // φ j = i} => (F j).obj X) j x
    (LinearEquiv.ofLinearMap (DirectSum.lof R {j : ι // φ j = i} (fun j => (F j).obj X) j₀)
      (DirectSum.component R _ _ j₀)
      (DirectSum.linearMap_ext R fun j => LinearMap.ext fun x => by
        by_cases hj : j = j₀
        · subst hj
          exact congrArg (DirectSum.lof R {j : ι // φ j = i} (fun j => (F j).obj X) j) (h₀ j x)
        · have := ModuleCat.subsingleton_of_isZero (h j hj X)
          rw [Subsingleton.elim x 0, map_zero, map_zero])
      (LinearMap.ext fun x => h₀ j₀ x)).toModuleIso)
    fun f => ModuleCat.hom_ext (LinearMap.ext fun x => (fold_map_lof φ F f j₀ x).symm)

variable [AddCommMonoid ι] [AddCommMonoid κ]

/-- The tensor product of two graded functors, in one degree. -/
def tensorFunctor (F : ι → T ⥤ ModuleCat.{u} R) (G : ι → T' ⥤ ModuleCat.{u} R) (n : ι) :
    T × T' ⥤ ModuleCat.{u} R where
  obj X := ModuleCat.of R
    (GradedModule.Tensor R (fun p => (F p).obj X.1) (fun q => (G q).obj X.2) n)
  map f := ModuleCat.ofHom (DirectSum.lmap fun pq : {ij : ι × ι // ij.1 + ij.2 = n} =>
    TensorProduct.map ((F pq.1.1).map f.1).hom ((G pq.1.2).map f.2).hom)
  map_id X := by
    simp only [prod_id_fst, prod_id_snd, CategoryTheory.Functor.map_id, ModuleCat.hom_id,
      TensorProduct.map_id]
    exact congrArg ModuleCat.ofHom DirectSum.lmap_id
  map_comp f g := by
    simp only [prod_comp_fst, prod_comp_snd, CategoryTheory.Functor.map_comp, ModuleCat.hom_comp,
      TensorProduct.map_comp]
    exact congrArg ModuleCat.ofHom (DirectSum.lmap_comp _ _)

/-- The maps of a tensor product of graded functors on homogeneous elements. -/
theorem tensorFunctor_map_lof [DecidableEq ι] (F : ι → T ⥤ ModuleCat.{u} R)
    (G : ι → T' ⥤ ModuleCat.{u} R) {X Y : T × T'} (f : X ⟶ Y) {n : ι}
    (pq : {ij : ι × ι // ij.1 + ij.2 = n}) (x : (F pq.1.1).obj X.1) (y : (G pq.1.2).obj X.2) :
    ((tensorFunctor F G n).map f).hom (DirectSum.lof R {ij : ι × ι // ij.1 + ij.2 = n}
        (fun pq => (F pq.1.1).obj X.1 ⊗[R] (G pq.1.2).obj X.2) pq (x ⊗ₜ y)) =
      DirectSum.lof R {ij : ι × ι // ij.1 + ij.2 = n}
        (fun pq => (F pq.1.1).obj Y.1 ⊗[R] (G pq.1.2).obj Y.2) pq
        (((F pq.1.1).map f.1).hom x ⊗ₜ ((G pq.1.2).map f.2).hom y) :=
  DirectSum.lmap_lof _ _ _

section Modules

variable [DecidableEq ι] [DecidableEq κ] (φ : ι →+ κ) (M N : ι → Type u)
  [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

variable (R) in
/-- The product of two elements of the regraded modules. -/
def foldTensorHom (i : κ) :
    GradedModule.Tensor R (fun a => ⨁ j : {j : ι // φ j = a}, M j)
        (fun b => ⨁ j : {j : ι // φ j = b}, N j) i →ₗ[R]
      ⨁ n : {n : ι // φ n = i}, GradedModule.Tensor R M N n :=
  DirectSum.toModule R _ _ fun ab => TensorProduct.lift (DirectSum.toModule R _ _ fun j =>
    LinearMap.flip (DirectSum.toModule R _ _ fun l => LinearMap.flip
      ((TensorProduct.mk R (M j) (N l)).compr₂
        (DirectSum.lof R {n : ι // φ n = i} (fun n => GradedModule.Tensor R M N n)
            ⟨j.1 + l.1, by rw [map_add, j.2, l.2, ab.2]⟩ ∘ₗ
          DirectSum.lof R {pq : ι × ι // pq.1 + pq.2 = j.1 + l.1} (fun pq => M pq.1.1 ⊗[R] N pq.1.2)
            ⟨(j.1, l.1), rfl⟩))))

/-- The product of two homogeneous elements. -/
theorem foldTensorHom_lof {i : κ} (j l : ι) (h : φ j + φ l = i) (x : M j) (y : N l) :
    foldTensorHom R φ M N i (DirectSum.lof R {ab : κ × κ // ab.1 + ab.2 = i}
        (fun ab => (⨁ j : {j : ι // φ j = ab.1.1}, M j) ⊗[R] ⨁ j : {j : ι // φ j = ab.1.2}, N j)
        ⟨(φ j, φ l), h⟩
        (DirectSum.lof R {j' : ι // φ j' = φ j} (fun j' => M j') ⟨j, rfl⟩ x ⊗ₜ
          DirectSum.lof R {l' : ι // φ l' = φ l} (fun l' => N l') ⟨l, rfl⟩ y)) =
      DirectSum.lof R {n : ι // φ n = i} (fun n => GradedModule.Tensor R M N n)
        ⟨j + l, (map_add φ j l).trans h⟩
          (DirectSum.lof R {pq : ι × ι // pq.1 + pq.2 = j + l} (fun pq => M pq.1.1 ⊗[R] N pq.1.2)
            ⟨(j, l), rfl⟩ (x ⊗ₜ y)) := by
  rw [foldTensorHom, DirectSum.toModule_lof, TensorProduct.lift.tmul, DirectSum.toModule_lof,
    LinearMap.flip_apply, DirectSum.toModule_lof]
  rfl

variable (R) in
/-- The homogeneous parts of the regraded tensor product. -/
def foldTensorInv (i : κ) :
    (⨁ n : {n : ι // φ n = i}, GradedModule.Tensor R M N n) →ₗ[R]
      GradedModule.Tensor R (fun a => ⨁ j : {j : ι // φ j = a}, M j)
        (fun b => ⨁ j : {j : ι // φ j = b}, N j) i :=
  DirectSum.toModule R _ _ fun n => DirectSum.toModule R _ _ fun pq =>
    DirectSum.lof R {ab : κ × κ // ab.1 + ab.2 = i}
        (fun ab => (⨁ j : {j : ι // φ j = ab.1.1}, M j) ⊗[R] ⨁ j : {j : ι // φ j = ab.1.2}, N j)
        ⟨(φ pq.1.1, φ pq.1.2), by rw [← map_add, pq.2, n.2]⟩ ∘ₗ
      TensorProduct.map
        (DirectSum.lof R {j' : ι // φ j' = φ pq.1.1} (fun j' => M j') ⟨pq.1.1, rfl⟩)
        (DirectSum.lof R {l' : ι // φ l' = φ pq.1.2} (fun l' => N l') ⟨pq.1.2, rfl⟩)

/-- The homogeneous parts of a product. -/
theorem foldTensorInv_lof {i : κ} (j l : ι) (h : φ (j + l) = i) (x : M j) (y : N l) :
    foldTensorInv R φ M N i (DirectSum.lof R {n : ι // φ n = i}
        (fun n => GradedModule.Tensor R M N n) ⟨j + l, h⟩
          (DirectSum.lof R {pq : ι × ι // pq.1 + pq.2 = j + l} (fun pq => M pq.1.1 ⊗[R] N pq.1.2)
            ⟨(j, l), rfl⟩ (x ⊗ₜ y))) =
      DirectSum.lof R {ab : κ × κ // ab.1 + ab.2 = i}
        (fun ab => (⨁ j : {j : ι // φ j = ab.1.1}, M j) ⊗[R] ⨁ j : {j : ι // φ j = ab.1.2}, N j)
        ⟨(φ j, φ l), (map_add φ j l).symm.trans h⟩
        (DirectSum.lof R {j' : ι // φ j' = φ j} (fun j' => M j') ⟨j, rfl⟩ x ⊗ₜ
          DirectSum.lof R {l' : ι // φ l' = φ l} (fun l' => N l') ⟨l, rfl⟩ y) := by
  rw [foldTensorInv, DirectSum.toModule_lof, DirectSum.toModule_lof]
  rfl

variable (R) in
/-- Regrading commutes with tensor products. -/
def foldTensorEquiv (i : κ) :
    GradedModule.Tensor R (fun a => ⨁ j : {j : ι // φ j = a}, M j)
        (fun b => ⨁ j : {j : ι // φ j = b}, N j) i ≃ₗ[R]
      ⨁ n : {n : ι // φ n = i}, GradedModule.Tensor R M N n :=
  LinearEquiv.ofLinearMap (foldTensorHom R φ M N i) (foldTensorInv R φ M N i)
    (by
      refine DirectSum.linearMap_ext R fun n => DirectSum.linearMap_ext R fun pq =>
        TensorProduct.ext' fun x y => ?_
      obtain ⟨n, hn⟩ := n
      obtain ⟨⟨j, l⟩, rfl : j + l = n⟩ := pq
      exact (congrArg _ (foldTensorInv_lof φ M N j l hn x y)).trans
        (foldTensorHom_lof φ M N j l _ x y))
    (by
      refine DirectSum.linearMap_ext R fun ab => TensorProduct.ext
        (DirectSum.linearMap_ext R fun j => LinearMap.ext fun x =>
          DirectSum.linearMap_ext R fun l => LinearMap.ext fun y => ?_)
      obtain ⟨⟨a, b⟩, hab⟩ := ab
      obtain ⟨j, rfl : φ j = a⟩ := j
      obtain ⟨l, rfl : φ l = b⟩ := l
      exact (congrArg _ (foldTensorHom_lof φ M N j l hab x y)).trans
        (foldTensorInv_lof φ M N j l _ x y))

end Modules

/-- Regrading commutes with tensor products of functors. -/
def foldTensor [DecidableEq ι] [DecidableEq κ] (φ : ι →+ κ) (F : ι → T ⥤ ModuleCat.{u} R)
    (G : ι → T' ⥤ ModuleCat.{u} R) (i : κ) :
    tensorFunctor (fold φ F) (fold φ G) i ≅ fold φ (tensorFunctor F G) i :=
  NatIso.ofComponents (fun X => (foldTensorEquiv R φ (fun p => (F p).obj X.1)
    (fun q => (G q).obj X.2) i).toModuleIso) fun {X Y} f => by
    refine ModuleCat.hom_ext (DirectSum.linearMap_ext R fun ab => TensorProduct.ext
      (DirectSum.linearMap_ext R fun j => LinearMap.ext fun x =>
        DirectSum.linearMap_ext R fun l => LinearMap.ext fun y => ?_))
    obtain ⟨⟨a, b⟩, hab⟩ := ab
    obtain ⟨j, rfl : φ j = a⟩ := j
    obtain ⟨l, rfl : φ l = b⟩ := l
    let x' := DirectSum.lof R {j' : ι // φ j' = φ j} (fun j' => (F j').obj X.1) ⟨j, rfl⟩ x
    let y' := DirectSum.lof R {l' : ι // φ l' = φ l} (fun l' => (G l').obj X.2) ⟨l, rfl⟩ y
    have h₁ := tensorFunctor_map_lof (fold φ F) (fold φ G) f ⟨(φ j, φ l), hab⟩ x' y'
    have h₂ : ((fold φ F (φ j)).map f.1).hom x' = _ := fold_map_lof φ F f.1 _ x
    have h₃ : ((fold φ G (φ l)).map f.2).hom y' = _ := fold_map_lof φ G f.2 _ y
    rw [h₂, h₃] at h₁
    refine (congrArg (foldTensorHom R φ (fun p => (F p).obj Y.1) (fun q => (G q).obj Y.2) i)
      h₁).trans ?_
    refine (foldTensorHom_lof φ (fun p => (F p).obj Y.1) (fun q => (G q).obj Y.2) j l hab _
      _).trans ?_
    have h₄ := foldTensorHom_lof (R := R) φ (fun p => (F p).obj X.1) (fun q => (G q).obj X.2) j l hab
      x y
    refine Eq.trans ?_ (congrArg ((fold φ (tensorFunctor F G) i).map f).hom h₄).symm
    refine Eq.trans ?_ (fold_map_lof φ (tensorFunctor F G) f _ _).symm
    exact congrArg _ (tensorFunctor_map_lof F G f ⟨(j, l), rfl⟩ x y).symm

end ComplementaryLemmas.PeriodicHomology

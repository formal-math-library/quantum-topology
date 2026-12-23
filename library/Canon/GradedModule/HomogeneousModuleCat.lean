/-
Graded modules over a commutative ring with the homogeneous linear maps of all degrees.
-/
import Canon.Lemmas.Soergel.Internal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# Graded modules with the homogeneous maps of all degrees

For a commutative ring `R`, placed in degree `0`, a graded module is an `R`-module that is the
internal direct sum of submodules, one for every integer.  The category `HomogeneousModuleCat R`
has the graded modules as objects and, as morphisms, the linear maps that are homogeneous of some
degree.  Its wide subcategory of maps of degree `0` is the category of graded modules in the
usual sense.  It is symmetric monoidal: the part of degree `n` of a tensor product is spanned by
the `x ⊗ y` with `x`, `y` homogeneous of degrees adding up to `n`, the ring is the unit, and the
exchange of factors carries no sign.

## Main definitions

* `HomogeneousModuleCat R`: the graded modules with the homogeneous maps.
* `LinearMap.IsHomogeneousOfDegree P Q f d`: `f` raises degrees by `d`.
* `HomogeneousModuleCat.forget R`: the functor to `R`-modules, which is faithful and braided.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

noncomputable section

universe u

/-- The linear map `f` is homogeneous of degree `d` for the families of submodules `P` and `Q`:
it carries `P n` into `Q (n + d)`. -/
def LinearMap.IsHomogeneousOfDegree {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (P : ℤ → Submodule R M) (Q : ℤ → Submodule R N)
    (f : M →ₗ[R] N) (d : ℤ) : Prop :=
  ∀ n, ∀ x ∈ P n, f x ∈ Q (n + d)

namespace LinearMap.IsHomogeneousOfDegree

variable {R : Type*} [CommRing R] {M N L M' N' : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L] [AddCommGroup M'] [Module R M']
  [AddCommGroup N'] [Module R N'] {P : ℤ → Submodule R M} {Q : ℤ → Submodule R N}
  {S : ℤ → Submodule R L}

/-- The identity is homogeneous of degree `0`. -/
theorem id : LinearMap.id.IsHomogeneousOfDegree P P 0 := fun n x hx => by
  rwa [add_zero]

/-- The degrees of homogeneous maps add under composition. -/
theorem comp {f : M →ₗ[R] N} {g : N →ₗ[R] L} {d e : ℤ} (hf : f.IsHomogeneousOfDegree P Q d)
    (hg : g.IsHomogeneousOfDegree Q S e) : (g ∘ₗ f).IsHomogeneousOfDegree P S (d + e) :=
  fun n x hx => by
    rw [← add_assoc]
    exact hg (n + d) (f x) (hf n x hx)

end LinearMap.IsHomogeneousOfDegree

/-- A graded module over the commutative ring `R`, placed in degree `0`: an `R`-module which is
the internal direct sum of its parts, one for every integer degree.  As objects of a category
these carry the linear maps that are homogeneous of some degree. -/
structure HomogeneousModuleCat (R : Type u) [CommRing R] where
  /-- The underlying module. -/
  carrier : ModuleCat.{u} R
  /-- The part of degree `n`. -/
  part : ℤ → Submodule R carrier
  /-- The module is the direct sum of its parts. -/
  isInternal : DirectSum.IsInternal part

namespace HomogeneousModuleCat

variable {R : Type u} [CommRing R]

/-- A morphism of graded modules: a linear map of the modules that is homogeneous of some
degree. -/
structure Hom (M N : HomogeneousModuleCat R) where
  /-- The linear map of the underlying modules. -/
  hom : M.carrier →ₗ[R] N.carrier
  /-- The map has a degree. -/
  exists_degree : ∃ d : ℤ, hom.IsHomogeneousOfDegree M.part N.part d

/-- The graded modules and the homogeneous maps form a category. -/
instance category : Category (HomogeneousModuleCat R) where
  Hom := Hom
  id M := ⟨LinearMap.id, 0, .id⟩
  comp f g :=
    ⟨g.hom ∘ₗ f.hom, by
      obtain ⟨d, hd⟩ := f.exists_degree
      obtain ⟨e, he⟩ := g.exists_degree
      exact ⟨d + e, hd.comp he⟩⟩

/-- A morphism is determined by its linear map. -/
@[ext]
theorem hom_ext {M N : HomogeneousModuleCat R} {f g : M ⟶ N} (h : f.hom = g.hom) : f = g := by
  change Hom M N at f g
  cases f
  cases g
  congr

variable (R) in
/-- The functor that forgets the grading. -/
def forget : HomogeneousModuleCat R ⥤ ModuleCat.{u} R where
  obj M := M.carrier
  map f := ModuleCat.ofHom f.hom

instance forget_faithful : (forget R).Faithful where
  map_injective h := hom_ext (congrArg ModuleCat.Hom.hom h)

/-- An isomorphism of graded modules from a linear equivalence that is homogeneous with its
inverse. -/
@[simps]
def isoOfLinearEquiv {M N : HomogeneousModuleCat R} (e : M.carrier ≃ₗ[R] N.carrier) {d d' : ℤ}
    (he : e.toLinearMap.IsHomogeneousOfDegree M.part N.part d)
    (he' : e.symm.toLinearMap.IsHomogeneousOfDegree N.part M.part d') : M ≅ N where
  hom := ⟨e.toLinearMap, d, he⟩
  inv := ⟨e.symm.toLinearMap, d', he'⟩
  hom_inv_id := hom_ext (LinearMap.ext e.symm_apply_apply)
  inv_hom_id := hom_ext (LinearMap.ext e.apply_symm_apply)

section Tensor

variable {M N L : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup L] [Module R L]

/-- The part of degree `n` of a tensor product: the span of the `x ⊗ y` with `x` of degree `p`,
`y` of degree `q` and `p + q = n`. -/
def tensorPart (P : ℤ → Submodule R M) (Q : ℤ → Submodule R N) (n : ℤ) :
    Submodule R (M ⊗[R] N) :=
  Submodule.span R {t | ∃ p q, p + q = n ∧ ∃ x ∈ P p, ∃ y ∈ Q q, x ⊗ₜ[R] y = t}

/-- The tensor of elements of degrees `p` and `q` has degree `p + q`. -/
theorem tmul_mem_tensorPart {P : ℤ → Submodule R M} {Q : ℤ → Submodule R N} {p q : ℤ} {x : M}
    {y : N} (hx : x ∈ P p) (hy : y ∈ Q q) : x ⊗ₜ[R] y ∈ tensorPart P Q (p + q) :=
  Submodule.subset_span ⟨p, q, rfl, x, hx, y, hy, rfl⟩

/-- A linear map out of a tensor product is homogeneous of degree `d` if it is so on the tensors
of homogeneous elements. -/
theorem isHomogeneousOfDegree_tensorPart {P : ℤ → Submodule R M} {Q : ℤ → Submodule R N}
    {S : ℤ → Submodule R L} {f : M ⊗[R] N →ₗ[R] L} {d : ℤ}
    (h : ∀ p q, ∀ x ∈ P p, ∀ y ∈ Q q, f (x ⊗ₜ[R] y) ∈ S (p + q + d)) :
    f.IsHomogeneousOfDegree (tensorPart P Q) S d := by
  intro n z hz
  refine Submodule.span_le (p := (S (n + d)).comap f).2 ?_ hz
  rintro _ ⟨p, q, rfl, x, hx, y, hy, rfl⟩
  exact h p q x hx y hy

/-- The parts of a tensor product of two internal direct sums form an internal direct sum. -/
theorem isInternal_tensorPart {P : ℤ → Submodule R M} {Q : ℤ → Submodule R N}
    (hP : DirectSum.IsInternal P) (hQ : DirectSum.IsInternal Q) :
    DirectSum.IsInternal (tensorPart P Q) := by
  have h : tensorPart P Q = Soergel.Internal.tensorPiece P Q := by
    funext n
    refine congrArg (Submodule.span R) (Set.ext fun t => ⟨?_, ?_⟩)
    · rintro ⟨p, q, rfl, x, hx, y, hy, rfl⟩
      exact ⟨p, x, y, hx, by simpa using hy, rfl⟩
    · rintro ⟨p, x, y, hx, hy, rfl⟩
      exact ⟨p, n - p, add_sub_cancel p n, x, hx, y, hy, rfl⟩
  rw [h]
  exact Soergel.Internal.isInternal_tensorPiece P Q hP hQ

/-- The tensor product of maps of degrees `d` and `e` has degree `d + e`. -/
theorem isHomogeneousOfDegree_map {M' N' : Type u} [AddCommGroup M'] [Module R M']
    [AddCommGroup N'] [Module R N'] {P : ℤ → Submodule R M} {Q : ℤ → Submodule R N}
    {P' : ℤ → Submodule R M'} {Q' : ℤ → Submodule R N'} {f : M →ₗ[R] M'} {g : N →ₗ[R] N'}
    {d e : ℤ} (hf : f.IsHomogeneousOfDegree P P' d) (hg : g.IsHomogeneousOfDegree Q Q' e) :
    (TensorProduct.map f g).IsHomogeneousOfDegree (tensorPart P Q) (tensorPart P' Q') (d + e) :=
  isHomogeneousOfDegree_tensorPart fun p q x hx y hy => by
    rw [add_add_add_comm]
    exact tmul_mem_tensorPart (hf p x hx) (hg q y hy)

end Tensor

/-- The ring in degree `0`: the part of degree `0` is everything, the others are zero. -/
def unitPart (R : Type u) [CommRing R] (n : ℤ) : Submodule R R :=
  if n = 0 then ⊤ else ⊥

/-- The ring is the direct sum of its parts. -/
theorem isInternal_unitPart : DirectSum.IsInternal (unitPart R) := by
  refine Soergel.Internal.isInternal_of_proj _ ?_
    (fun n => if n = 0 then LinearMap.id else 0) (fun n v hv => ?_) (fun i j hij v hv => ?_)
  · exact eq_top_iff.2 (le_iSup_of_le 0 (by simp [unitPart]))
  · by_cases hn : n = 0
    · simp [hn]
    · simp only [unitPart, hn, if_false, Submodule.mem_bot] at hv
      simp [hv]
  · by_cases hj : j = 0
    · simp [show i ≠ 0 by omega]
    · simp only [unitPart, hj, if_false, Submodule.mem_bot] at hv
      simp [hv]

/-- An element of the ring of a non-zero degree is zero. -/
theorem eq_zero_or_of_mem_unitPart {n : ℤ} {r : R} (hr : r ∈ unitPart R n) : n = 0 ∨ r = 0 := by
  by_cases hn : n = 0
  · exact Or.inl hn
  · exact Or.inr (by simpa [unitPart, hn] using hr)

variable (M N L : HomogeneousModuleCat R)

/-- The tensor product of two graded modules. -/
abbrev tensor : HomogeneousModuleCat R :=
  ⟨ModuleCat.of R (M.carrier ⊗[R] N.carrier), tensorPart M.part N.part,
    isInternal_tensorPart M.isInternal N.isInternal⟩

variable (R) in
/-- The ring as a graded module. -/
abbrev unit : HomogeneousModuleCat R :=
  ⟨ModuleCat.of R R, unitPart R, isInternal_unitPart⟩

variable {M N L} in
/-- The tensor product of two morphisms. -/
abbrev tensorMap {M' N' : HomogeneousModuleCat R} (f : M ⟶ M') (g : N ⟶ N') :
    M.tensor N ⟶ M'.tensor N' :=
  ⟨TensorProduct.map f.hom g.hom, by
    obtain ⟨d, hd⟩ := f.exists_degree
    obtain ⟨e, he⟩ := g.exists_degree
    exact ⟨d + e, isHomogeneousOfDegree_map hd he⟩⟩

/-- The associativity isomorphism, of degree `0`. -/
def tensorAssoc : (M.tensor N).tensor L ≅ M.tensor (N.tensor L) :=
  isoOfLinearEquiv (TensorProduct.assoc R M.carrier N.carrier L.carrier) (d := 0) (d' := 0)
    (isHomogeneousOfDegree_tensorPart fun p q z hz y hy => by
      have h : ((TensorProduct.assoc R M.carrier N.carrier L.carrier).toLinearMap ∘ₗ
          (TensorProduct.mk R _ _).flip y).IsHomogeneousOfDegree (tensorPart M.part N.part)
          (tensorPart M.part (tensorPart N.part L.part)) q := by
        refine isHomogeneousOfDegree_tensorPart fun a b x hx x' hx' => ?_
        rw [add_assoc]
        exact tmul_mem_tensorPart hx (tmul_mem_tensorPart hx' hy)
      simpa using h p z hz)
    (isHomogeneousOfDegree_tensorPart fun p q x hx z hz => by
      have h : ((TensorProduct.assoc R M.carrier N.carrier L.carrier).symm.toLinearMap ∘ₗ
          TensorProduct.mk R _ _ x).IsHomogeneousOfDegree (tensorPart N.part L.part)
          (tensorPart (tensorPart M.part N.part) L.part) p := by
        refine isHomogeneousOfDegree_tensorPart fun a b y hy y' hy' => ?_
        rw [show a + b + p = p + a + b by omega]
        exact tmul_mem_tensorPart (tmul_mem_tensorPart hx hy) hy'
      have := h q z hz
      rw [add_comm q p] at this
      simpa using this)

/-- The left unit isomorphism, of degree `0`. -/
def tensorLeftUnit : (unit R).tensor M ≅ M :=
  isoOfLinearEquiv (TensorProduct.lid R M.carrier) (d := 0) (d' := 0)
    (isHomogeneousOfDegree_tensorPart fun p q r hr x hx => by
      rcases eq_zero_or_of_mem_unitPart hr with rfl | rfl
      · simpa using Submodule.smul_mem _ r hx
      · simp)
    (fun n x hx => by
      simpa using tmul_mem_tensorPart (P := unitPart R) (p := 0) (x := (1 : R))
        (by simp [unitPart]) hx)

/-- The right unit isomorphism, of degree `0`. -/
def tensorRightUnit : M.tensor (unit R) ≅ M :=
  isoOfLinearEquiv (TensorProduct.rid R M.carrier) (d := 0) (d' := 0)
    (isHomogeneousOfDegree_tensorPart fun p q x hx r hr => by
      rcases eq_zero_or_of_mem_unitPart hr with rfl | rfl
      · simpa using Submodule.smul_mem _ r hx
      · simp)
    (fun n x hx => by
      simpa using tmul_mem_tensorPart (Q := unitPart R) (q := 0) (y := (1 : R))
        hx (by simp [unitPart]))

/-- The exchange of the two factors, of degree `0` and without sign. -/
def tensorComm : M.tensor N ≅ N.tensor M :=
  isoOfLinearEquiv (TensorProduct.comm R M.carrier N.carrier) (d := 0) (d' := 0)
    (isHomogeneousOfDegree_tensorPart fun p q x hx y hy => by
      rw [add_zero, add_comm p q]
      exact tmul_mem_tensorPart hy hx)
    (isHomogeneousOfDegree_tensorPart fun q p y hy x hx => by
      rw [add_zero, add_comm q p]
      exact tmul_mem_tensorPart hx hy)

instance monoidalCategoryStruct : MonoidalCategoryStruct (HomogeneousModuleCat R) where
  tensorObj := tensor
  whiskerLeft X _ _ f := tensorMap (𝟙 X) f
  whiskerRight f Y := tensorMap f (𝟙 Y)
  tensorHom f g := tensorMap f g
  tensorUnit := unit R
  associator := tensorAssoc
  leftUnitor := tensorLeftUnit
  rightUnitor := tensorRightUnit

variable (R) in
/-- Forgetting the grading carries the tensor product to that of modules. -/
def inducingFunctorData : Monoidal.InducingFunctorData (forget R) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq _ _ _ _ := by ext1; exact TensorProduct.ext rfl
  whiskerRight_eq _ _ := by ext1; exact TensorProduct.ext rfl
  tensorHom_eq _ _ := by ext1; exact TensorProduct.ext rfl
  associator_eq _ _ _ := by ext1; exact TensorProduct.ext (TensorProduct.ext rfl)
  leftUnitor_eq _ := by ext1; exact TensorProduct.ext rfl
  rightUnitor_eq _ := by ext1; exact TensorProduct.ext rfl

/-- The graded modules with the homogeneous maps form a monoidal category. -/
instance monoidalCategory : MonoidalCategory (HomogeneousModuleCat R) :=
  Monoidal.induced (forget R) (inducingFunctorData R)

instance forget_monoidal : (forget R).Monoidal :=
  Monoidal.fromInducedMonoidal (forget R) (inducingFunctorData R)

/-- The exchange of factors is a braiding. -/
instance braidedCategory : BraidedCategory (HomogeneousModuleCat R) :=
  BraidedCategory.ofFaithful (forget R) tensorComm fun X Y => by
    ext1
    exact TensorProduct.ext rfl

instance forget_braided : (forget R).Braided where
  braided X Y := by
    ext1
    exact TensorProduct.ext rfl

/-- The category is symmetric monoidal. -/
instance symmetricCategory : SymmetricCategory (HomogeneousModuleCat R) :=
  SymmetricCategory.ofFaithful (forget R)

end HomogeneousModuleCat

end

import Canon.Lemmas.CategoryTheory.Enriched.DGCycles
import Canon.Lemmas.CategoryTheory.Enriched.DGHomotopy
import Canon.Lemmas.CategoryTheory.Enriched.DGTensorCycles

/-!
# The homology category of a differential graded symmetric monoidal category

Let `C` be a differential graded symmetric monoidal category over a commutative ring `k`: each
`Hom_C (X, Y)` is a chain complex of `k`-modules, with differential of degree `-1`, composition
and the tensor product of morphisms are chain maps, and the associativity and symmetry
isomorphisms are closed of degree `0`. The homology category `H_* C` has the objects of `C`; its
morphisms from `X` to `Y` are the graded module `H_* (Hom_C (X, Y))` of the homology of the
complex of morphisms; classes compose and are tensored as their representatives are in `C`, and
the associativity and symmetry isomorphisms are the classes of those of `C`. It is a graded
symmetric monoidal category, presented here as a differential graded symmetric monoidal category
whose differentials are zero.
-/

universe v u w

namespace CategoryTheory

namespace EnrichedDGCategory

variable (k : Type w) [CommRing k] (C : Type u) [EnrichedDGCategory.{v} k C]

/-- The cycles of degree `n` of the complex `Hom_C (X, Y)`: the closed morphisms of degree
`n`. -/
def homCycles (X Y : C) (n : ℤ) : Submodule k ((hom (k := k) X Y).X n) :=
  LinearMap.ker ((hom (k := k) X Y).d n (n - 1)).hom

/-- The boundaries of degree `n` of the complex `Hom_C (X, Y)`, among its cycles: the closed
morphisms of degree `n` in the image of the differential from degree `n + 1`. -/
def homBoundaries (X Y : C) (n : ℤ) : Submodule k (homCycles k C X Y n) :=
  (LinearMap.range ((hom (k := k) X Y).d (1 + n) n).hom).comap (homCycles k C X Y n).subtype

variable {k C}

/-- The composition of closed morphisms, which is closed. -/
def cyclesComp {X Y Z : C} {p q n : ℤ} (h : p + q = n) :
    homCycles k C Y Z p →ₗ[k] homCycles k C X Y q →ₗ[k] homCycles k C X Z n :=
  LinearMap.mk₂ k
    (fun g f ↦ ⟨comp p q n h g.1 f.1, LinearMap.mem_ker.2
      (d_comp_eq_zero h (LinearMap.mem_ker.1 g.2) (LinearMap.mem_ker.1 f.2))⟩)
    (fun _ _ _ ↦ Subtype.ext (LinearMap.map_add₂ _ _ _ _))
    (fun _ _ _ ↦ Subtype.ext (LinearMap.map_smul₂ _ _ _ _))
    (fun _ _ _ ↦ Subtype.ext (map_add _ _ _)) (fun _ _ _ ↦ Subtype.ext (map_smul _ _ _))

/-- The composition of homology classes of morphisms: the class of the composite of
representatives. It is well defined because the composite of a cycle and a boundary, on either
side, is a boundary. -/
def homologyComp {X Y Z : C} {p q n : ℤ} (h : p + q = n) :
    (homCycles k C Y Z p ⧸ homBoundaries k C Y Z p) →ₗ[k]
      (homCycles k C X Y q ⧸ homBoundaries k C X Y q) →ₗ[k]
        homCycles k C X Z n ⧸ homBoundaries k C X Z n :=
  (homBoundaries k C Y Z p).liftQ
    (((homBoundaries k C X Y q).liftQ
      (((cyclesComp h).compr₂ (homBoundaries k C X Z n).mkQ).flip)
      (fun f hf ↦ LinearMap.mem_ker.2 (LinearMap.ext fun g ↦ by
        obtain ⟨z, hz⟩ := hf
        refine (Submodule.Quotient.mk_eq_zero _).2 ?_
        change comp p q n h g.1 f.1 ∈ LinearMap.range _
        rw [← show _ = f.1 from hz]
        exact comp_d_mem_range' h (by omega) (LinearMap.mem_ker.1 g.2) z))).flip)
    (fun g hg ↦ LinearMap.mem_ker.2 (LinearMap.ext fun f ↦ by
      obtain ⟨z, hz⟩ := hg
      induction f using Submodule.Quotient.induction_on with
      | H f =>
        refine (Submodule.Quotient.mk_eq_zero _).2 ?_
        change comp p q n h g.1 f.1 ∈ LinearMap.range _
        rw [← show _ = g.1 from hz]
        exact comp_d_mem_range h (by omega) z (LinearMap.mem_ker.1 f.2)))

/-- The composite of the classes of two closed morphisms is the class of their composite. -/
theorem homologyComp_mk {X Y Z : C} {p q n : ℤ} (h : p + q = n) (g : homCycles k C Y Z p)
    (f : homCycles k C X Y q) :
    homologyComp h (Submodule.Quotient.mk g) (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (cyclesComp h g f) :=
  rfl

/-- The class of the identity of `X`, which is closed of degree `0`. -/
def homologyId (X : C) : homCycles k C X X 0 ⧸ homBoundaries k C X X 0 :=
  Submodule.Quotient.mk ⟨id (k := k) X, LinearMap.mem_ker.2 (d_id X)⟩

/-- The class of the identity is a left unit for the composition of homology classes. -/
theorem homologyComp_id_left {X Y : C} {q : ℤ}
    (f : homCycles k C X Y q ⧸ homBoundaries k C X Y q) :
    homologyComp (zero_add q) (homologyId Y) f = f := by
  induction f using Submodule.Quotient.induction_on with
  | H f => exact congrArg Submodule.Quotient.mk (Subtype.ext (id_comp (k := k) q f.1))

/-- The class of the identity is a right unit for the composition of homology classes. -/
theorem homologyComp_id_right {X Y : C} {p : ℤ}
    (g : homCycles k C X Y p ⧸ homBoundaries k C X Y p) :
    homologyComp (add_zero p) g (homologyId X) = g := by
  induction g using Submodule.Quotient.induction_on with
  | H g => exact congrArg Submodule.Quotient.mk (Subtype.ext (comp_id (k := k) p g.1))

/-- The composition of homology classes is associative. -/
theorem homologyComp_assoc {W X Y Z : C} {p q r pq qr n : ℤ} (h₁ : p + q = pq) (h₂ : pq + r = n)
    (h₃ : q + r = qr) (h₄ : p + qr = n) (c : homCycles k C Y Z p ⧸ homBoundaries k C Y Z p)
    (b : homCycles k C X Y q ⧸ homBoundaries k C X Y q)
    (a : homCycles k C W X r ⧸ homBoundaries k C W X r) :
    homologyComp h₂ (homologyComp h₁ c b) a = homologyComp h₄ c (homologyComp h₃ b a) := by
  induction c using Submodule.Quotient.induction_on with
  | H c =>
    induction b using Submodule.Quotient.induction_on with
    | H b =>
      induction a using Submodule.Quotient.induction_on with
      | H a =>
        exact congrArg Submodule.Quotient.mk
          (Subtype.ext (assoc (k := k) p q r pq qr n h₁ h₂ h₃ h₄ c.1 b.1 a.1))

/-- The Leibniz rule for the zero differentials of the homology of the complexes of
morphisms. -/
theorem homologyComp_zero {X Y Z : C} {p q p' q' n' : ℤ} (h₁ : p' + q = n') (h₂ : p + q' = n')
    (ε : ℤˣ) (g : homCycles k C Y Z p ⧸ homBoundaries k C Y Z p)
    (f : homCycles k C X Y q ⧸ homBoundaries k C X Y q) :
    (0 : homCycles k C X Z n' ⧸ homBoundaries k C X Z n') =
      homologyComp h₁ (0 : homCycles k C Y Z p' ⧸ homBoundaries k C Y Z p') f +
        ε • homologyComp h₂ g (0 : homCycles k C X Y q' ⧸ homBoundaries k C X Y q') := by
  rw [map_zero, LinearMap.zero_apply, map_zero, smul_zero, add_zero]

variable (k C)

/-- The graded module `H_* (Hom_C (X, Y))` of the homology of the complex of morphisms, as a
complex with zero differential: in degree `n` the cycles modulo the boundaries. -/
noncomputable def homologyComplex (X Y : C) : ChainComplex (ModuleCat.{v} k) ℤ where
  X n := ModuleCat.of k (homCycles k C X Y n ⧸ homBoundaries k C X Y n)
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := Limits.zero_comp

/-- The objects of the homology category of `C`: those of `C`. -/
def HomologyCategory (k : Type w) [CommRing k] (C : Type u) [EnrichedDGCategory.{v} k C] :
    Type u :=
  C

variable {C} in
/-- The object of the homology category of `C` over an object of `C`. -/
def HomologyCategory.of (X : C) : HomologyCategory k C :=
  X

/-- The differential graded category structure of the homology category: the morphisms from `X`
to `Y` are the graded `k`-module `H_* (Hom_C (X, Y))` with zero differential, the composite of two
classes is the class of the composite of representatives, and the identities are the classes of
the identities of `C`. -/
@[reducible]
noncomputable def homologyDG : EnrichedDGCategory.{v} k (HomologyCategory k C) where
  hom (X Y : C) := homologyComplex k C X Y
  comp p q n h := homologyComp (by omega)
  id (X : C) := homologyId X
  leibniz _ _ _ _ _ _ _ _ _ _ g f := homologyComp_zero (by omega) (by omega) _ g f
  id_comp _ f := homologyComp_id_left f
  comp_id _ g := homologyComp_id_right g
  assoc _ _ _ _ _ _ _ _ _ _ c b a :=
    homologyComp_assoc (by omega) (by omega) (by omega) (by omega) c b a

section Tensor

open SymmetricMonoidal

variable {k C} [SymmetricMonoidal k C]

/-- The tensor product of closed morphisms, which is closed. -/
def cyclesTensor {X X' Y Y' : C} {p q n : ℤ} (h : p + q = n) :
    homCycles k C X X' p →ₗ[k] homCycles k C Y Y' q →ₗ[k]
      homCycles k C (tensorObj (k := k) X Y) (tensorObj (k := k) X' Y') n :=
  LinearMap.mk₂ k
    (fun f g ↦ ⟨tensorHom p q n h f.1 g.1, LinearMap.mem_ker.2
      (d_tensorHom_eq_zero h (LinearMap.mem_ker.1 f.2) (LinearMap.mem_ker.1 g.2))⟩)
    (fun _ _ _ ↦ Subtype.ext (LinearMap.map_add₂ _ _ _ _))
    (fun _ _ _ ↦ Subtype.ext (LinearMap.map_smul₂ _ _ _ _))
    (fun _ _ _ ↦ Subtype.ext (map_add _ _ _)) (fun _ _ _ ↦ Subtype.ext (map_smul _ _ _))

/-- The tensor product of homology classes of morphisms: the class of the tensor product of
representatives. It is well defined because the tensor product of a cycle and a boundary, on
either side, is a boundary. -/
def homologyTensor {X X' Y Y' : C} {p q n : ℤ} (h : p + q = n) :
    (homCycles k C X X' p ⧸ homBoundaries k C X X' p) →ₗ[k]
      (homCycles k C Y Y' q ⧸ homBoundaries k C Y Y' q) →ₗ[k]
        homCycles k C (tensorObj (k := k) X Y) (tensorObj (k := k) X' Y') n ⧸
          homBoundaries k C (tensorObj (k := k) X Y) (tensorObj (k := k) X' Y') n :=
  (homBoundaries k C X X' p).liftQ
    (((homBoundaries k C Y Y' q).liftQ
      (((cyclesTensor h).compr₂
        (homBoundaries k C (tensorObj (k := k) X Y) (tensorObj (k := k) X' Y') n).mkQ).flip)
      (fun g hg ↦ LinearMap.mem_ker.2 (LinearMap.ext fun f ↦ by
        obtain ⟨z, hz⟩ := hg
        refine (Submodule.Quotient.mk_eq_zero _).2 ?_
        change tensorHom p q n h f.1 g.1 ∈ LinearMap.range _
        rw [← show _ = g.1 from hz]
        exact tensorHom_d_mem_range' h (by omega) (LinearMap.mem_ker.1 f.2) z))).flip)
    (fun f hf ↦ LinearMap.mem_ker.2 (LinearMap.ext fun g ↦ by
      obtain ⟨z, hz⟩ := hf
      induction g using Submodule.Quotient.induction_on with
      | H g =>
        refine (Submodule.Quotient.mk_eq_zero _).2 ?_
        change tensorHom p q n h f.1 g.1 ∈ LinearMap.range _
        rw [← show _ = f.1 from hz]
        exact tensorHom_d_mem_range h (by omega) z (LinearMap.mem_ker.1 g.2)))

/-- The tensor product of the classes of two closed morphisms is the class of their tensor
product. -/
theorem homologyTensor_mk {X X' Y Y' : C} {p q n : ℤ} (h : p + q = n) (f : homCycles k C X X' p)
    (g : homCycles k C Y Y' q) :
    homologyTensor h (Submodule.Quotient.mk f) (Submodule.Quotient.mk g) =
      Submodule.Quotient.mk (cyclesTensor h f g) :=
  rfl

/-- The Leibniz rule for the tensor product and the zero differentials of the homology of the
complexes of morphisms. -/
theorem homologyTensor_zero {X X' Y Y' : C} {p q p' q' n' : ℤ} (h₁ : p' + q = n')
    (h₂ : p + q' = n') (ε : ℤˣ) (f : homCycles k C X X' p ⧸ homBoundaries k C X X' p)
    (g : homCycles k C Y Y' q ⧸ homBoundaries k C Y Y' q) :
    (0 : homCycles k C (tensorObj (k := k) X Y) (tensorObj (k := k) X' Y') n' ⧸
        homBoundaries k C (tensorObj (k := k) X Y) (tensorObj (k := k) X' Y') n') =
      homologyTensor h₁ (0 : homCycles k C X X' p' ⧸ homBoundaries k C X X' p') g +
        ε • homologyTensor h₂ f (0 : homCycles k C Y Y' q' ⧸ homBoundaries k C Y Y' q') := by
  rw [map_zero, LinearMap.zero_apply, map_zero, smul_zero, add_zero]

/-- The tensor product of the classes of two identities is the class of the identity. -/
theorem homologyTensor_id (X Y : C) :
    homologyTensor (add_zero 0) (homologyId X) (homologyId Y) =
      homologyId (tensorObj (k := k) X Y) :=
  congrArg Submodule.Quotient.mk (Subtype.ext (tensorHom_id (k := k) X Y))

/-- The interchange law for homology classes, with the Koszul sign:
`(f ⊗ g) ∘ (f' ⊗ g') = (-1) ^ (|g| |f'|) (f ∘ f') ⊗ (g ∘ g')`. -/
theorem homologyTensor_comp {X X' X'' Y Y' Y'' : C} {p q p' q' m m' n₁ n₂ n : ℤ}
    (hm : p + p' = m) (hm' : q + q' = m') (h₁ : p + q = n₁) (h₂ : p' + q' = n₂)
    (h : n₁ + n₂ = n) (h' : m + m' = n)
    (f : homCycles k C X' X'' p ⧸ homBoundaries k C X' X'' p)
    (g : homCycles k C Y' Y'' q ⧸ homBoundaries k C Y' Y'' q)
    (f' : homCycles k C X X' p' ⧸ homBoundaries k C X X' p')
    (g' : homCycles k C Y Y' q' ⧸ homBoundaries k C Y Y' q') :
    homologyComp h (homologyTensor h₁ f g) (homologyTensor h₂ f' g') =
      (q * p').negOnePow • homologyTensor h' (homologyComp hm f f') (homologyComp hm' g g') := by
  induction f using Submodule.Quotient.induction_on with
  | H f =>
    induction g using Submodule.Quotient.induction_on with
    | H g =>
      induction f' using Submodule.Quotient.induction_on with
      | H f' =>
        induction g' using Submodule.Quotient.induction_on with
        | H g' =>
          exact congrArg Submodule.Quotient.mk (Subtype.ext
            (tensorHom_comp (k := k) p q p' q' m m' n₁ n₂ n hm hm' h₁ h₂ h h' f.1 g.1 f'.1 g'.1))

/-- The class of the associativity isomorphism, which is closed of degree `0`. -/
def homologyAssociator (X Y Z : C) :
    homCycles k C (tensorObj (k := k) (tensorObj (k := k) X Y) Z)
        (tensorObj (k := k) X (tensorObj (k := k) Y Z)) 0 ⧸
      homBoundaries k C (tensorObj (k := k) (tensorObj (k := k) X Y) Z)
        (tensorObj (k := k) X (tensorObj (k := k) Y Z)) 0 :=
  Submodule.Quotient.mk ⟨associator (k := k) X Y Z, LinearMap.mem_ker.2 (d_associator X Y Z _)⟩

/-- The class of the inverse of the associativity isomorphism. -/
def homologyAssociatorInv (X Y Z : C) :
    homCycles k C (tensorObj (k := k) X (tensorObj (k := k) Y Z))
        (tensorObj (k := k) (tensorObj (k := k) X Y) Z) 0 ⧸
      homBoundaries k C (tensorObj (k := k) X (tensorObj (k := k) Y Z))
        (tensorObj (k := k) (tensorObj (k := k) X Y) Z) 0 :=
  Submodule.Quotient.mk
    ⟨associatorInv (k := k) X Y Z, LinearMap.mem_ker.2 (d_associatorInv X Y Z)⟩

/-- The class of the symmetry isomorphism, which is closed of degree `0`. -/
def homologyBraiding (X Y : C) :
    homCycles k C (tensorObj (k := k) X Y) (tensorObj (k := k) Y X) 0 ⧸
      homBoundaries k C (tensorObj (k := k) X Y) (tensorObj (k := k) Y X) 0 :=
  Submodule.Quotient.mk ⟨braiding (k := k) X Y, LinearMap.mem_ker.2 (d_braiding X Y _)⟩

/-- The classes of the associativity isomorphisms are natural:
`a ∘ ((f ⊗ g) ⊗ e) = (f ⊗ (g ⊗ e)) ∘ a`. -/
theorem homologyAssociator_naturality {X X' Y Y' Z Z' : C} {p q r m m' n : ℤ} (hm : p + q = m)
    (hm' : q + r = m') (h : m + r = n) (h' : p + m' = n)
    (f : homCycles k C X X' p ⧸ homBoundaries k C X X' p)
    (g : homCycles k C Y Y' q ⧸ homBoundaries k C Y Y' q)
    (e : homCycles k C Z Z' r ⧸ homBoundaries k C Z Z' r) :
    homologyComp (zero_add n) (homologyAssociator X' Y' Z')
        (homologyTensor h (homologyTensor hm f g) e) =
      homologyComp (add_zero n) (homologyTensor h' f (homologyTensor hm' g e))
        (homologyAssociator X Y Z) := by
  induction f using Submodule.Quotient.induction_on with
  | H f =>
    induction g using Submodule.Quotient.induction_on with
    | H g =>
      induction e using Submodule.Quotient.induction_on with
      | H e =>
        exact congrArg Submodule.Quotient.mk (Subtype.ext
          (associator_naturality (k := k) p q r m m' n hm hm' h h' f.1 g.1 e.1))

/-- The classes of the symmetry isomorphisms are natural up to the Koszul sign:
`s ∘ (f ⊗ g) = (-1) ^ (|f| |g|) (g ⊗ f) ∘ s`. -/
theorem homologyBraiding_naturality {X X' Y Y' : C} {p q n : ℤ} (h : p + q = n) (h' : q + p = n)
    (f : homCycles k C X X' p ⧸ homBoundaries k C X X' p)
    (g : homCycles k C Y Y' q ⧸ homBoundaries k C Y Y' q) :
    homologyComp (zero_add n) (homologyBraiding X' Y') (homologyTensor h f g) =
      (p * q).negOnePow •
        homologyComp (add_zero n) (homologyTensor h' g f) (homologyBraiding X Y) := by
  induction f using Submodule.Quotient.induction_on with
  | H f =>
    induction g using Submodule.Quotient.induction_on with
    | H g =>
      exact congrArg Submodule.Quotient.mk (Subtype.ext
        (braiding_naturality (k := k) p q n h h' f.1 g.1))

/-- The symmetric monoidal structure of the homology category: the tensor product of objects is
that of `C`, the tensor product of two classes is the class of the tensor product of
representatives, and the associativity and symmetry isomorphisms are the classes of those of
`C`. -/
@[reducible]
noncomputable def homologySymmetricMonoidal :
    @SymmetricMonoidal k _ (HomologyCategory k C) (homologyDG k C) :=
  letI := homologyDG k C
  { tensorObj := fun X Y : C ↦ tensorObj (k := k) (C := C) X Y
    tensorHom := fun _ _ _ _ ↦ homologyTensor (by omega)
    d_tensorHom := fun _ _ _ _ f g ↦ homologyTensor_zero (by omega) (by omega) _ f g
    tensorHom_id := fun X Y : C ↦ homologyTensor_id X Y
    tensorHom_comp := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g f' g' ↦
      homologyTensor_comp (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        f g f' g'
    associator := fun X Y Z : C ↦ homologyAssociator X Y Z
    associatorInv := fun X Y Z : C ↦ homologyAssociatorInv X Y Z
    d_associator := fun _ _ _ _ ↦ rfl
    associatorInv_comp_associator := fun X Y Z : C ↦ congrArg Submodule.Quotient.mk
      (Subtype.ext (associatorInv_comp_associator (k := k) X Y Z))
    associator_comp_associatorInv := fun X Y Z : C ↦ congrArg Submodule.Quotient.mk
      (Subtype.ext (associator_comp_associatorInv (k := k) X Y Z))
    associator_naturality := fun _ _ _ _ _ _ _ _ _ _ f g e ↦
      homologyAssociator_naturality (by omega) (by omega) (by omega) (by omega) f g e
    braiding := fun X Y : C ↦ homologyBraiding X Y
    d_braiding := fun _ _ _ ↦ rfl
    braiding_comp_braiding := fun X Y : C ↦ congrArg Submodule.Quotient.mk
      (Subtype.ext (braiding_comp_braiding (k := k) X Y))
    braiding_naturality := fun _ _ _ _ _ f g ↦
      homologyBraiding_naturality (by omega) (by omega) f g
    pentagon := fun W X Y Z : C ↦ congrArg Submodule.Quotient.mk
      (Subtype.ext (pentagon (k := k) W X Y Z))
    hexagon := fun X Y Z : C ↦ congrArg Submodule.Quotient.mk
      (Subtype.ext (hexagon (k := k) X Y Z)) }

end Tensor

/-- The homology category `H_* C` of a differential graded symmetric monoidal category `C` over
`k`, as a graded symmetric monoidal category. Its objects are those of `C`; its morphisms from
`X` to `Y` are the graded `k`-module `H_* (Hom_C (X, Y))`, in degree `n` the closed morphisms of
degree `n` modulo the boundaries; the composite and the tensor product of two classes are the
classes of the composite and of the tensor product of representatives; the identities and the
associativity and symmetry isomorphisms are the classes of those of `C`. The value is the pair of
the graded category, a differential graded category whose differentials are zero, and of its
symmetric monoidal structure with the Koszul signs of `C`.

Convention: the base is any commutative ring (the source: a field). As in the source, a dgsm category (`SymmetricMonoidal`) need not have a unit object; a graded symmetric monoidal category is such a structure with zero differentials, so `H_* C` is given no unit object either.

See more: costello-tcft-calabi-yau p.21 -/
noncomputable def homologyCategory [SymmetricMonoidal k C] :
    (dg : EnrichedDGCategory.{v} k (HomologyCategory k C)) ×
      @SymmetricMonoidal k _ (HomologyCategory k C) dg :=
  ⟨homologyDG k C, homologySymmetricMonoidal⟩

/-- The graded category `H_* C`: the first component of `homologyCategory`. -/
noncomputable instance homologyCategory.enrichedDGCategory [SymmetricMonoidal k C] :
    EnrichedDGCategory.{v} k (HomologyCategory k C) :=
  (homologyCategory k C).1

/-- The symmetric monoidal structure of `H_* C`: the second component of `homologyCategory`. -/
noncomputable instance homologyCategory.symmetricMonoidal [SymmetricMonoidal k C] :
    SymmetricMonoidal k (HomologyCategory k C) :=
  (homologyCategory k C).2

end EnrichedDGCategory

end CategoryTheory

import Canon.CategoryTheory.Enriched.DGHomology
import Canon.CategoryTheory.Enriched.DGSymmetricMonoidal.Sanity
import Canon.CategoryTheory.Enriched.DGZeroHomology.Sanity
import Canon.Lemmas.CategoryTheory.Enriched.GradedLineDG
import Canon.Lemmas.CategoryTheory.Enriched.OfChainDGCategory
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Tests for the homology category of a differential graded symmetric monoidal category

General properties (the morphisms of degree `n` are the classes of the closed morphisms of degree
`n`, two of them equal exactly when the representatives differ by a boundary, and they form the
homology of the complex of morphisms in the sense of `HomologicalComplex.homology`; the
differentials are zero; classes compose and are tensored as their representatives; the
associativity and symmetry isomorphisms are the classes of those of the category; the symmetry is
natural up to the Koszul sign), the comparison in degree `0` with the category
`EnrichedDGCategory.ZeroHomology`, categories with zero differentials, such as the graded lines,
where nothing is identified and the symmetry of the odd line with itself is `-1`, the dual numbers
`k[ε]` with `d ε = c`, where the homology is `k / (c)` in degree `0` with the product of scalars
as tensor product, vanishes in all degrees for `d ε = 1` over `ℚ`, and is `k[ε]` itself for
`d ε = 0`, and the comparison with `ChainDGCategory.HomologyCategory`.
-/

namespace CategoryTheory

namespace EnrichedDGCategory

namespace HomologyCategorySanity

open SymmetricMonoidal

universe w v u

attribute [local instance] SymmetricMonoidalSanity.dualNumberSymmetricMonoidal
  SymmetricMonoidalSanity.gradedLineSymmetricMonoidal
  SymmetricMonoidalSanity.symmetricMonoidalOfChain

section General

variable (k : Type w) [CommRing k] (C : Type u) [EnrichedDGCategory.{v} k C]
  [SymmetricMonoidal k C]

/-- The class in `H_* C` of a closed morphism of degree `n`. -/
def homologyClass (X Y : C) (n : ℤ) :
    homCycles k C X Y n →ₗ[k]
      (hom (k := k) (HomologyCategory.of k X) (HomologyCategory.of k Y)).X n :=
  (homBoundaries k C X Y n).mkQ

/-- The graded category `H_* C` and its symmetric monoidal structure, in which everything below is
stated, are the two components of `homologyCategory`. -/
theorem homologyCategory_eq_mk :
    homologyCategory k C =
      ⟨homologyCategory.enrichedDGCategory k C, homologyCategory.symmetricMonoidal k C⟩ :=
  rfl

variable {k C}

/-- Every morphism of degree `n` of `H_* C` is the class of a closed morphism of degree `n`. -/
theorem homologyClass_surjective (X Y : C) (n : ℤ) :
    Function.Surjective (homologyClass k C X Y n) :=
  Submodule.mkQ_surjective _

/-- Two closed morphisms of degree `n` have the same class in `H_* C` exactly when they differ by
the differential of a morphism of degree `n + 1`. -/
theorem homologyClass_eq_iff {X Y : C} {n : ℤ} (f g : homCycles k C X Y n) :
    homologyClass k C X Y n f = homologyClass k C X Y n g ↔
      ∃ z : (hom (k := k) X Y).X (1 + n),
        ((hom (k := k) X Y).d (1 + n) n).hom z = Subtype.val f - Subtype.val g :=
  (Submodule.Quotient.eq _).trans Iff.rfl

/-- The link with Mathlib's homology of a complex: the morphisms of degree `n` of `H_* C` from
`X` to `Y` form a module linearly equivalent to the homology in degree `n` of the complex
`Hom_C (X, Y)`, in the sense of `HomologicalComplex.homology`. -/
theorem nonempty_hom_linearEquiv_homology (X Y : C) (n : ℤ) :
    Nonempty ((hom (k := k) (HomologyCategory.of k X) (HomologyCategory.of k Y)).X n ≃ₗ[k]
      ((hom (k := k) X Y).homology n : ModuleCat.{v} k)) := by
  have e₁ := (hom (k := k) X Y).homologyIsoSc' (1 + n) n (n - 1) (by simp [add_comm]) (by simp)
  have e₂ := ((hom (k := k) X Y).sc' (1 + n) n (n - 1)).moduleCatHomologyIso
  have e₃ : (homCycles k C X Y n ⧸ homBoundaries k C X Y n) ≃ₗ[k]
      (LinearMap.ker ((hom (k := k) X Y).sc' (1 + n) n (n - 1)).g.hom ⧸
        LinearMap.range ((hom (k := k) X Y).sc' (1 + n) n (n - 1)).moduleCatToCycles) :=
    Submodule.quotEquivOfEq _ _ (LinearMap.range_codRestrict _ _ _).symm
  exact ⟨e₃.trans (e₁ ≪≫ e₂).toLinearEquiv.symm⟩

/-- `H_* C` is a graded category: its differentials are zero. -/
theorem d_homologyCategory (X Y : HomologyCategory k C) (i j : ℤ) :
    (hom (k := k) X Y).d i j = 0 :=
  rfl

/-- Classes compose as their representatives: the composite of two closed morphisms is closed,
and its class is the composite of their classes. -/
theorem comp_homologyClass {X Y Z : C} {p q n : ℤ} (h : p + q = n) (g : homCycles k C Y Z p)
    (f : homCycles k C X Y q) :
    ∃ hgf : comp p q n h (Subtype.val g) (Subtype.val f) ∈ homCycles k C X Z n,
      comp p q n h (homologyClass k C Y Z p g) (homologyClass k C X Y q f) =
        homologyClass k C X Z n ⟨comp p q n h (Subtype.val g) (Subtype.val f), hgf⟩ :=
  ⟨(cyclesComp h g f).2, rfl⟩

/-- The identity of `X` in `H_* C` is the class of the identity of `X` in `C`, which is closed. -/
theorem id_eq_homologyClass (X : C) :
    ∃ hX : id (k := k) X ∈ homCycles k C X X 0,
      id (k := k) (HomologyCategory.of k X) =
        homologyClass k C X X 0 ⟨id (k := k) X, hX⟩ :=
  ⟨LinearMap.mem_ker.2 (d_id X), rfl⟩

/-- Closed morphisms of degree `0` that are inverse to each other in `C`, such as the unit
isomorphisms of `C` when it has a unit object, have classes inverse to each other in `H_* C`. -/
theorem comp_homologyClass_eq_id_of_comp_eq_id {X Y : C} (f : homCycles k C X Y 0)
    (g : homCycles k C Y X 0)
    (h : comp 0 0 0 rfl (Subtype.val g) (Subtype.val f) = id (k := k) X) :
    comp 0 0 0 rfl (homologyClass k C Y X 0 g) (homologyClass k C X Y 0 f) =
      id (k := k) (HomologyCategory.of k X) :=
  congrArg (homologyClass k C X X 0) (Subtype.ext h)

/-- The link with `EnrichedDGCategory.ZeroHomology`, the category `H₀C`: two closed morphisms of
degree `0` have the same class in degree `0` of `H_* C` exactly when they are the same morphism
of `H₀C`. -/
theorem homologyClass_eq_iff_toZeroHomology_map_eq {X Y : ZeroCycles k C} (f g : X ⟶ Y) :
    homologyClass k C X.as Y.as 0 f = homologyClass k C X.as Y.as 0 g ↔
      (ZeroHomologySanity.toZeroHomology k C).map f =
        (ZeroHomologySanity.toZeroHomology k C).map g :=
  (homologyClass_eq_iff (k := k) (C := C) (X := X.as) (Y := Y.as) (n := 0) f g).trans
    (ZeroHomologySanity.toZeroHomology_map_eq_iff f g).symm

/-- In a differential graded category with zero differentials every morphism is closed and
nothing is identified: the class map is a bijection. -/
theorem homologyClass_bijective_of_d_eq_zero
    (hd : ∀ (X Y : C) (i j : ℤ), (hom (k := k) X Y).d i j = 0) (X Y : C) (n : ℤ) :
    homCycles k C X Y n = ⊤ ∧ Function.Bijective (homologyClass k C X Y n) := by
  refine ⟨?_, ?_, homologyClass_surjective X Y n⟩
  · rw [homCycles, hd]
    exact LinearMap.ker_zero
  · intro f g hfg
    obtain ⟨z, hz⟩ := (homologyClass_eq_iff f g).1 hfg
    rw [hd] at hz
    exact Subtype.ext (sub_eq_zero.1 hz.symm)

end General

section Examples

variable {k : Type u} [CommRing k]

/-- The example: in degree `0` of the homology of the dual numbers `k[ε]` with `d ε = c`, two
scalars have the same class exactly when they differ by a multiple of `c`, so that the morphisms
of degree `0` are `k / (c)`. -/
theorem homologyClass_dualNumberZ_eq_iff (c a b : k) :
    homologyClass k (DualNumberObj c) .pt .pt 0 (dualNumberZ c a) =
        homologyClass k (DualNumberObj c) .pt .pt 0 (dualNumberZ c b) ↔ ∃ z, c * z = a - b :=
  (homologyClass_eq_iff_toZeroHomology_map_eq (dualNumberZ c a) (dualNumberZ c b)).trans
    (ZeroHomologySanity.toZeroHomology_map_dualNumberZ_eq_iff c a b)

/-- A computed value: over `ℤ` with `d ε = 2`, the classes of `0` and `1` in degree `0` are
distinct, and the class of `2` is that of `0`. -/
theorem homologyClass_dualNumberZ_int_two :
    homologyClass ℤ (DualNumberObj (2 : ℤ)) .pt .pt 0 (dualNumberZ 2 1) ≠
        homologyClass ℤ (DualNumberObj (2 : ℤ)) .pt .pt 0 (dualNumberZ 2 0) ∧
      homologyClass ℤ (DualNumberObj (2 : ℤ)) .pt .pt 0 (dualNumberZ 2 2) =
        homologyClass ℤ (DualNumberObj (2 : ℤ)) .pt .pt 0 (dualNumberZ 2 0) := by
  refine ⟨fun h ↦ ?_, (homologyClass_dualNumberZ_eq_iff _ _ _).2 ⟨1, by norm_num⟩⟩
  obtain ⟨z, hz⟩ := (homologyClass_dualNumberZ_eq_iff _ _ _).1 h
  omega

/-- Over the field `ℚ` with `d ε = 1` the complex of morphisms is acyclic: the morphisms of the
homology category vanish in every degree. -/
theorem subsingleton_homology_dualNumber_rat_one (n : ℤ) :
    Subsingleton ((hom (k := ℚ)
      (HomologyCategory.of ℚ (DualNumberObj.pt : DualNumberObj (1 : ℚ)))
      (HomologyCategory.of ℚ (DualNumberObj.pt : DualNumberObj (1 : ℚ)))).X n) := by
  suffices h : ∀ f : homCycles ℚ (DualNumberObj (1 : ℚ)) .pt .pt n,
      homologyClass ℚ (DualNumberObj (1 : ℚ)) .pt .pt n f = 0 by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨f, rfl⟩ := homologyClass_surjective (k := ℚ) (C := DualNumberObj (1 : ℚ)) .pt .pt n x
    obtain ⟨g, rfl⟩ := homologyClass_surjective (k := ℚ) (C := DualNumberObj (1 : ℚ)) .pt .pt n y
    rw [h f, h g]
  intro f
  have hf : dualNumberDif (1 : ℚ) n (n - 1) f.1 = 0 := LinearMap.mem_ker.1 f.2
  have hs : ((Subtype.val f : dualNumberDeg ℚ n) : DualNumber ℚ).snd = 0 := by
    have h₁ := congrArg (fun x : dualNumberDeg ℚ (n - 1) ↦ (x : DualNumber ℚ).fst) hf
    have h₂ := congrArg TrivSqZeroExt.fst (dualNumberDif_apply (1 : ℚ) (sub_add_cancel n 1) f.1)
    rw [fst_dualNumberD, one_mul] at h₂
    exact h₂.symm.trans h₁
  rw [← map_zero (homologyClass ℚ (DualNumberObj (1 : ℚ)) .pt .pt n), homologyClass_eq_iff]
  refine ⟨(⟨TrivSqZeroExt.inr ((Subtype.val f : dualNumberDeg ℚ n) : DualNumber ℚ).fst,
    fun _ ↦ rfl, fun hn ↦ ?_⟩ : dualNumberDeg ℚ (1 + n)), Subtype.ext ?_⟩
  · exact (f.1 : dualNumberDeg ℚ n).2.1 (by omega)
  · refine (dualNumberDif_apply (1 : ℚ) (add_comm n 1) _).trans ((dualNumberD_inr 1 _).trans ?_)
    rw [one_mul, Submodule.coe_zero, sub_zero]
    exact TrivSqZeroExt.ext rfl hs.symm

/-- With `d ε = 0` the differentials vanish, every dual number of degree `n` is closed and the
class map is a bijection: the morphisms of the homology category are the dual numbers. -/
theorem homologyClass_dualNumber_zero_bijective (n : ℤ) :
    homCycles k (DualNumberObj (0 : k)) .pt .pt n = ⊤ ∧
      Function.Bijective (homologyClass k (DualNumberObj (0 : k)) .pt .pt n) :=
  homologyClass_bijective_of_d_eq_zero (fun _ _ i j ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
    by_cases h : j + 1 = i
    · exact Subtype.ext ((dualNumberDif_apply (0 : k) h x).trans
        (by rw [dualNumberD, zero_smul]; rfl))
    · exact congrArg (fun φ : dualNumberDeg k i →ₗ[k] dualNumberDeg k j ↦ φ x)
        (dualNumberDif_eq_zero (0 : k) h))) DualNumberObj.pt DualNumberObj.pt n

/-- Over `ℚ` with `d ε = 0` the homology category has a nonzero morphism of degree `1`, the class
of `ε`: the grading of the homology is that of the complex of morphisms. -/
theorem not_subsingleton_homology_dualNumber_rat_zero :
    ¬ Subsingleton ((hom (k := ℚ)
      (HomologyCategory.of ℚ (DualNumberObj.pt : DualNumberObj (0 : ℚ)))
      (HomologyCategory.of ℚ (DualNumberObj.pt : DualNumberObj (0 : ℚ)))).X 1) := fun h ↦ by
  have h₁ := (homologyClass_dualNumber_zero_bijective (k := ℚ) 1).2.1
    (h.elim (homologyClass ℚ (DualNumberObj (0 : ℚ)) .pt .pt 1
        ⟨(⟨TrivSqZeroExt.inr 1, fun _ ↦ rfl, fun h ↦ absurd rfl h⟩ : dualNumberDeg ℚ 1), by
          rw [(homologyClass_dualNumber_zero_bijective (k := ℚ) 1).1]
          exact Submodule.mem_top⟩)
      (homologyClass ℚ (DualNumberObj (0 : ℚ)) .pt .pt 1 0))
  have h₂ := congrArg (fun x : homCycles ℚ (DualNumberObj (0 : ℚ)) .pt .pt 1 ↦
    ((Subtype.val x : dualNumberDeg ℚ 1) : DualNumber ℚ).snd) h₁
  exact one_ne_zero h₂

/-- The graded lines `k[deg a]`, with morphisms the scalars placed in degree `deg b - deg a`, have
zero differentials: their homology category has the same morphisms. -/
theorem homologyClass_gradedLine_bijective {M : Type u} [AddCommSemigroup M] (deg : AddHom M ℤ)
    (a b : M) (n : ℤ) :
    homCycles k (GradedLineObj deg) a b n = ⊤ ∧
      Function.Bijective (homologyClass k (GradedLineObj deg) a b n) :=
  homologyClass_bijective_of_d_eq_zero (C := GradedLineObj deg) (fun _ _ _ _ ↦ rfl) a b n

end Examples

section OfChainDGCategory

open ChainDGCategory

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C] [DGSymmetricMonoidalCategory R C]

/-- A cycle of degree `n` of the complex of morphisms of a `ChainDGCategory`, as a morphism of
its category of closed morphisms. -/
def closedOfCycle {X Y : C} {n : ℤ} (f : homCycles R (Enriched C) X Y n) :
    (⟨X⟩ : WideSubcategory (closed C)) ⟶ ⟨Y⟩ :=
  ⟨((Subtype.val f : homDeg X Y n) : X ⟶ Y), (homDif_apply (sub_add_cancel n 1) _).symm.trans
    (congrArg Subtype.val (show homDif X Y n (n - 1) (Subtype.val f : homDeg X Y n) = 0 from
      LinearMap.mem_ker.1 f.2))⟩

/-- The link with `ChainDGCategory.HomologyCategory`, the category of all closed morphisms of a
`ChainDGCategory` modulo boundaries, without the grading: two closed morphisms of the same degree
`n` are identified there exactly when they have the same class in degree `n` of `H_*`. -/
theorem homologyCategory_map_eq_iff {X Y : C} {n : ℤ} (f g : homCycles R (Enriched C) X Y n) :
    (Quotient.functor (boundaryRel C)).map (closedOfCycle f) =
        (Quotient.functor (boundaryRel C)).map (closedOfCycle g) ↔
      homologyClass R (Enriched C) X Y n f = homologyClass R (Enriched C) X Y n g := by
  refine (Quotient.functor_map_eq_iff _ _ _).trans
    ((Iff.intro ?_ ?_).trans (homologyClass_eq_iff f g).symm)
  · rintro ⟨h, hh⟩
    obtain ⟨z, hz, hzd⟩ := exists_mem_homDeg_d_eq
      (sub_mem (Subtype.val f : homDeg X Y n).2 (Subtype.val g : homDeg X Y n).2) hh
    exact ⟨(⟨z, by rwa [add_comm]⟩ : homDeg X Y (1 + n)),
      Subtype.ext ((homDif_apply (add_comm n 1) _).trans hzd)⟩
  · rintro ⟨(z : homDeg X Y (1 + n)), hz⟩
    exact ⟨z, (homDif_apply (add_comm n 1) z).symm.trans (congrArg Subtype.val hz)⟩

end OfChainDGCategory

section Tensor

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]
  [SymmetricMonoidal k C]

/-- The tensor product of two objects of `H_* C` is their tensor product in `C`. -/
theorem tensorObj_of (X Y : C) :
    tensorObj k (HomologyCategory.of k X) (HomologyCategory.of k Y) =
      HomologyCategory.of k (tensorObj k X Y) :=
  rfl

/-- Classes are tensored as their representatives: the tensor product of two closed morphisms is
closed, and its class is the tensor product of their classes. -/
theorem tensorHom_homologyClass {X X' Y Y' : C} {p q n : ℤ} (h : p + q = n)
    (f : homCycles k C X X' p) (g : homCycles k C Y Y' q) :
    ∃ hfg : tensorHom p q n h (Subtype.val f) (Subtype.val g) ∈
        homCycles k C (tensorObj k X Y) (tensorObj k X' Y') n,
      tensorHom p q n h (homologyClass k C X X' p f) (homologyClass k C Y Y' q g) =
        homologyClass k C (tensorObj k X Y) (tensorObj k X' Y') n
          ⟨tensorHom p q n h (Subtype.val f) (Subtype.val g), hfg⟩ :=
  ⟨(cyclesTensor h f g).2, rfl⟩

/-- The tensor product of `H_* C` is well defined on classes: the class of `f ⊗ g` is unchanged
when `f` and `g` are changed by boundaries. -/
theorem homologyClass_tensorHom_congr {X X' Y Y' : C} {p q n : ℤ} (h : p + q = n)
    {f f' : homCycles k C X X' p} {g g' : homCycles k C Y Y' q}
    (z : (hom (k := k) X X').X (1 + p)) (w : (hom (k := k) Y Y').X (1 + q))
    (hz : ((hom (k := k) X X').d (1 + p) p).hom z = Subtype.val f - Subtype.val f')
    (hw : ((hom (k := k) Y Y').d (1 + q) q).hom w = Subtype.val g - Subtype.val g') :
    tensorHom p q n h (homologyClass k C X X' p f) (homologyClass k C Y Y' q g) =
      tensorHom p q n h (homologyClass k C X X' p f') (homologyClass k C Y Y' q g') := by
  rw [(homologyClass_eq_iff f f').2 ⟨z, hz⟩, (homologyClass_eq_iff g g').2 ⟨w, hw⟩]

/-- The associativity isomorphism of `H_* C` is the class of that of `C`, which is closed. -/
theorem associator_eq_homologyClass (X Y Z : C) :
    ∃ ha : associator (k := k) X Y Z ∈ homCycles k C (tensorObj k (tensorObj k X Y) Z)
        (tensorObj k X (tensorObj k Y Z)) 0,
      associator (k := k) (HomologyCategory.of k X) (HomologyCategory.of k Y)
          (HomologyCategory.of k Z) =
        homologyClass k C (tensorObj k (tensorObj k X Y) Z) (tensorObj k X (tensorObj k Y Z)) 0
          ⟨associator (k := k) X Y Z, ha⟩ :=
  ⟨LinearMap.mem_ker.2 (d_associator X Y Z _), rfl⟩

/-- The symmetry isomorphism of `H_* C` is the class of that of `C`, which is closed. -/
theorem braiding_eq_homologyClass (X Y : C) :
    ∃ hs : braiding (k := k) X Y ∈ homCycles k C (tensorObj k X Y) (tensorObj k Y X) 0,
      braiding (k := k) (HomologyCategory.of k X) (HomologyCategory.of k Y) =
        homologyClass k C (tensorObj k X Y) (tensorObj k Y X) 0 ⟨braiding (k := k) X Y, hs⟩ :=
  ⟨LinearMap.mem_ker.2 (d_braiding X Y _), rfl⟩

/-- `H_* C` is graded symmetric: on classes `f` of degree `p` and `g` of degree `q` the symmetry
exchanges the factors of a tensor product up to the Koszul sign,
`s ∘ (f ⊗ g) = (-1) ^ (p q) (g ⊗ f) ∘ s`, and `s ∘ s = 1`. -/
theorem braiding_homologyCategory {X X' Y Y' : HomologyCategory k C} {p q n : ℤ} (h : p + q = n)
    (h' : q + p = n) (f : (hom (k := k) X X').X p) (g : (hom (k := k) Y Y').X q) :
    comp 0 n n (zero_add n) (braiding (k := k) X' Y') (tensorHom p q n h f g) =
        (p * q).negOnePow • comp n 0 n (add_zero n) (tensorHom q p n h' g f)
          (braiding (k := k) X Y) ∧
      comp 0 0 0 rfl (braiding (k := k) Y X) (braiding (k := k) X Y) =
        id (k := k) (tensorObj k X Y) :=
  ⟨braiding_naturality p q n h h' f g, braiding_comp_braiding X Y⟩

/-- The tensor product of the homology of the dual numbers `k[ε]` with `d ε = c` is the product:
in degree `0` the tensor product of the classes of the scalars `a` and `b` is the class of
`a b`. -/
theorem tensorHom_homologyClass_dualNumberZ {k : Type u} [CommRing k] (c a b : k) :
    tensorHom 0 0 0 rfl (homologyClass k (DualNumberObj c) .pt .pt 0 (dualNumberZ c a))
        (homologyClass k (DualNumberObj c) .pt .pt 0 (dualNumberZ c b)) =
      homologyClass k (DualNumberObj c) .pt .pt 0 (dualNumberZ c (a * b)) :=
  congrArg (homologyClass k (DualNumberObj c) .pt .pt 0)
    (Subtype.ext (Subtype.ext (TrivSqZeroExt.inl_mul_inl k a b)))

/-- A computed value: over `ℤ` with `d ε = 2` the tensor square of the class of `1` is the class
of `1`, which is not zero, and the tensor product of the classes of `2` and `1` is zero. -/
theorem tensorHom_homologyClass_dualNumberZ_int_two :
    tensorHom 0 0 0 rfl (homologyClass ℤ (DualNumberObj (2 : ℤ)) .pt .pt 0 (dualNumberZ 2 1))
          (homologyClass ℤ (DualNumberObj (2 : ℤ)) .pt .pt 0 (dualNumberZ 2 1)) ≠ 0 ∧
      tensorHom 0 0 0 rfl (homologyClass ℤ (DualNumberObj (2 : ℤ)) .pt .pt 0 (dualNumberZ 2 2))
          (homologyClass ℤ (DualNumberObj (2 : ℤ)) .pt .pt 0 (dualNumberZ 2 1)) = 0 := by
  have h0 : homologyClass ℤ (DualNumberObj (2 : ℤ)) .pt .pt 0 (dualNumberZ 2 0) = 0 :=
    map_zero (homologyClass ℤ (DualNumberObj (2 : ℤ)) .pt .pt 0)
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [tensorHom_homologyClass_dualNumberZ] at h
    obtain ⟨z, hz⟩ := (homologyClass_dualNumberZ_eq_iff _ _ _).1 (h.trans h0.symm)
    omega
  · rw [tensorHom_homologyClass_dualNumberZ]
    exact ((homologyClass_dualNumberZ_eq_iff _ _ _).2 ⟨1, by norm_num⟩).trans h0

/-- The graded line `ℚ[n]`, as an object of the category of graded lines indexed by `ℤ`. -/
abbrev line (n : ℤ) : GradedLineObj (AddHom.id ℤ) := n

/-- The Koszul sign in homology. For the graded lines `ℚ[n]`, whose homology category has the
same morphisms, the symmetry of the odd line `ℚ[1]` with itself is `-1`, and that of the even line
`ℚ[2]` with itself is `1`. -/
theorem braiding_homology_gradedLine_rat :
    braiding (k := ℚ) (HomologyCategory.of ℚ (line 1)) (HomologyCategory.of ℚ (line 1)) =
        -id (k := ℚ) (tensorObj ℚ (HomologyCategory.of ℚ (line 1))
          (HomologyCategory.of ℚ (line 1))) ∧
      braiding (k := ℚ) (HomologyCategory.of ℚ (line 2)) (HomologyCategory.of ℚ (line 2)) =
        id (k := ℚ) (tensorObj ℚ (HomologyCategory.of ℚ (line 2))
          (HomologyCategory.of ℚ (line 2))) := by
  have key₁ : (⟨gradedLineBraiding (k := ℚ) (deg := AddHom.id ℤ) 1 1, LinearMap.mem_ker.2 rfl⟩ :
      homCycles ℚ (GradedLineObj (AddHom.id ℤ)) (line (1 + 1)) (line (1 + 1)) 0) =
      -⟨gradedLineId (k := ℚ) (deg := AddHom.id ℤ) (1 + 1), LinearMap.mem_ker.2 rfl⟩ :=
    Subtype.ext (Subtype.ext (show gradedLineSign ℚ (1 * 1) = -(1 : ℚ) from
      gradedLineSign_of_odd ⟨0, rfl⟩))
  have key₂ : (⟨gradedLineBraiding (k := ℚ) (deg := AddHom.id ℤ) 2 2, LinearMap.mem_ker.2 rfl⟩ :
      homCycles ℚ (GradedLineObj (AddHom.id ℤ)) (line (2 + 2)) (line (2 + 2)) 0) =
      ⟨gradedLineId (k := ℚ) (deg := AddHom.id ℤ) (2 + 2), LinearMap.mem_ker.2 rfl⟩ :=
    Subtype.ext (Subtype.ext (show gradedLineSign ℚ (2 * 2) = (1 : ℚ) from
      gradedLineSign_of_even ⟨2, rfl⟩))
  exact ⟨(congrArg (homologyClass ℚ (GradedLineObj (AddHom.id ℤ)) (line (1 + 1)) (line (1 + 1)) 0)
      key₁).trans (map_neg _ _),
    congrArg (homologyClass ℚ (GradedLineObj (AddHom.id ℤ)) (line (2 + 2)) (line (2 + 2)) 0) key₂⟩

end Tensor

end HomologyCategorySanity

end EnrichedDGCategory

end CategoryTheory

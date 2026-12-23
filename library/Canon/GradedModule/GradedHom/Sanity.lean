import Canon.GradedModule.GradedHom
import Canon.Lemmas.GradedModule.RaisingMaps
import Canon.Lemmas.KLR.Duality
import Canon.Lemmas.KLR.OneStrandGrading
import Canon.KLR.Grading
import Mathlib.Algebra.DirectSum.Module

/-!
# Tests for the graded space of homomorphisms

The part of degree `t` of `HOM(M, N)` consists of the linear maps that raise the degree by
`t`, each of them exactly once; the summand `Hom(M, N{a})` is the part of degree `-a`; the
scalars of the ground ring act through the algebra; the sum of the components embeds the
direct sum of the parts into the linear maps from `M` to `N`, onto all of them when `M` is
finitely generated; and `HOM(A, N)` is `N` with its grading, also for the
Khovanov–Lauda–Rouquier algebras. For the algebra `R(i)` of one strand over the rationals, the
multiplication by the dot is an element of degree `2` of `HOM(R(i), R(i))`, there is no
element of degree `-2` other than zero, and none of degree `-2` in `HOM(R(i), R(i){2})`.
-/

namespace GradedModuleCatB.GradedHomSanity

universe u v

open CategoryTheory DirectSum

section General

variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {M N : GradedModuleCatB 𝒜}

/-- An element of the part of degree `t` of `HOM(M, N)` raises the degree by `t`. -/
theorem apply_mem_deg {t : ℤ} (f : gradedHom M N t) {d : ℤ} {x : M} (hx : x ∈ M.deg d) :
    ((f : M ⟶ N⟦-t⟧).1 x : N) ∈ N.deg (d + t) := by
  have h : ((f : M ⟶ N⟦-t⟧).1 x : N) ∈ N.deg (d - -t) := hom_mem_deg (f : M ⟶ N⟦-t⟧) hx
  rwa [sub_neg_eq_add] at h

/-- The part of degree `t` of `HOM(M, N)` consists of the linear maps from `M` to `N` that
raise the degree by `t`: each such map is exactly one element of the part of degree `t`. -/
theorem existsUnique_of_linearMap (t : ℤ) (g : M →ₗ[A] N)
    (hg : ∀ (d : ℤ) (x : M), x ∈ M.deg d → g x ∈ N.deg (d + t)) :
    ∃! f : gradedHom M N t, ∀ x : M, ((f : M ⟶ N⟦-t⟧).1 x : N) = g x := by
  have hg' : ∀ (d : ℤ) (x : M), x ∈ M.deg d → g x ∈ (N⟦-t⟧).deg d := fun d x hx => by
    change g x ∈ N.deg (d - -t)
    rw [sub_neg_eq_add]
    exact hg d x hx
  exact ⟨ofLinearMap (N := N⟦-t⟧) g hg', fun x => rfl,
    fun f hf => hom_ext_apply (f := (f : M ⟶ N⟦-t⟧)) fun x => hf x⟩

/-- The summand `Hom(M, N{a})` is the part of degree `-a` of `HOM(M, N)`: a degree-preserving
map from `M` to the shift of `N` by `a` is exactly one element of the part of degree `-a`. -/
theorem existsUnique_of_hom_shift (a : ℤ) (f : M ⟶ N⟦a⟧) :
    ∃! g : gradedHom M N (-a), ∀ x : M, ((g : M ⟶ N⟦- -a⟧).1 x : N) = f.1 x :=
  existsUnique_of_linearMap (N := N) (-a) (show M →ₗ[A] N from f.1) fun d x hx => by
    have h : (f.1 x : N) ∈ N.deg (d - a) := hom_mem_deg f hx
    rwa [sub_eq_add_neg] at h

/-- A scalar of the ground ring acts on the part of degree `t` of `HOM(M, N)` through the
algebra. -/
theorem smul_apply (r : k) {t : ℤ} (f : gradedHom M N t) (x : M) :
    (((r • f : gradedHom M N t) : M ⟶ N⟦-t⟧).1 x : N) =
      algebraMap k A r • ((f : M ⟶ N⟦-t⟧).1 x : N) :=
  rfl

/-- The elements of the part of degree `t` of `HOM(M, N)` are added as maps. -/
theorem add_apply {t : ℤ} (f g : gradedHom M N t) (x : M) :
    (((f + g : gradedHom M N t) : M ⟶ N⟦-t⟧).1 x : N) =
      ((f : M ⟶ N⟦-t⟧).1 x : N) + ((g : M ⟶ N⟦-t⟧).1 x : N) :=
  rfl

/-- The linear map under an element of the part of degree `t` of `HOM(M, N)`, as an additive
map. -/
def valHom (M N : GradedModuleCatB 𝒜) (t : ℤ) : gradedHom M N t →+ (M →ₗ[A] N) where
  toFun f := (f : M ⟶ N⟦-t⟧).1
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The sum of the components of an element of the direct sum of the parts of `HOM(M, N)`, a
linear map from `M` to `N`. -/
def realize (M N : GradedModuleCatB 𝒜) : (⨁ t : ℤ, gradedHom M N t) →+ (M →ₗ[A] N) :=
  DirectSum.toAddMonoid fun t : ℤ => valHom M N t

/-- On an element with one component, the sum of the components is that component. -/
theorem realize_of (t : ℤ) (f : gradedHom M N t) (x : M) :
    realize M N (DirectSum.of (fun s : ℤ => gradedHom M N s) t f) x =
      (f : M ⟶ N⟦-t⟧).1 x := by
  exact DFunLike.congr_fun (DirectSum.toAddMonoid_of (β := fun s : ℤ => gradedHom M N s)
    (γ := M →ₗ[A] N) (fun t : ℤ => valHom M N t) t f) x

/-- An element of the direct sum of the parts of `HOM(M, N)` has finitely many components
that are not zero. -/
theorem exists_finset_component_eq_zero (φ : ⨁ t : ℤ, gradedHom M N t) :
    ∃ s : Finset ℤ, ∀ t : ℤ, t ∉ s → φ t = 0 := by
  classical
  exact ⟨DFinsupp.support φ, fun t ht => DFinsupp.notMem_support_iff.1 ht⟩

/-- The sum of the components of an element is the finite sum of its components. -/
theorem realize_eq_sum (φ : ⨁ t : ℤ, gradedHom M N t) (s : Finset ℤ)
    (hs : ∀ t : ℤ, t ∉ s → φ t = 0) : realize M N φ = ∑ t ∈ s, valHom M N t (φ t) := by
  classical
  have h1 : φ = ∑ t ∈ s, DirectSum.of (fun s : ℤ => gradedHom M N s) t (φ t) := by
    refine DFinsupp.ext fun u => ?_
    rw [DFinsupp.finsetSum_apply]
    by_cases hu : u ∈ s
    · rw [Finset.sum_eq_single_of_mem u hu fun b _ hb =>
        DirectSum.of_eq_of_ne (β := fun s : ℤ => gradedHom M N s) b u _ hb.symm]
      exact (DirectSum.of_eq_same (β := fun s : ℤ => gradedHom M N s) _ _).symm
    · rw [hs u hu]
      exact (Finset.sum_eq_zero fun b hb =>
        DirectSum.of_eq_of_ne (β := fun s : ℤ => gradedHom M N s) b u _
          fun h : u = b => hu (h.symm ▸ hb)).symm
  conv_lhs => rw [h1]
  rw [map_sum]
  exact Finset.sum_congr rfl fun t _ => LinearMap.ext fun x => realize_of t (φ t) x

/-- An element of the direct sum of the parts of `HOM(M, N)` is determined by the sum of its
components: the direct sum embeds into the linear maps from `M` to `N`. -/
theorem realize_injective : Function.Injective (realize M N) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun φ hφ => ?_
  obtain ⟨s, hs⟩ := exists_finset_component_eq_zero φ
  rw [realize_eq_sum φ s hs] at hφ
  refine DFinsupp.ext fun t => ?_
  by_cases ht : t ∈ s
  · exact hom_ext (f := (φ t : M ⟶ N⟦-t⟧)) (g := 0)
      (eq_zero_of_raising_sum_eq_zero M N s (fun u => valHom M N u (φ u))
        (fun u n x hx => apply_mem_deg (φ u) hx) hφ ht)
  · exact hs t ht

/-- For a finitely generated module `M`, the direct sum of the parts of `HOM(M, N)` is the
space of all linear maps from `M` to `N`: every linear map is the sum of the components of an
element. -/
theorem realize_surjective [Module.Finite A M] : Function.Surjective (realize M N) := by
  intro f
  obtain ⟨s, g, hg, hf⟩ := exists_raising_sum_eq M N f
  have hg' : ∀ (t d : ℤ) (x : M), x ∈ M.deg d → g t x ∈ (N⟦-t⟧).deg d := fun t d x hx => by
    change g t x ∈ N.deg (d - -t)
    rw [sub_neg_eq_add]
    exact hg t d x hx
  refine ⟨∑ t ∈ s, DirectSum.of (fun s : ℤ => gradedHom M N s) t
    (ofLinearMap (N := N⟦-t⟧) (g t) (hg' t)), ?_⟩
  rw [map_sum, hf]
  exact Finset.sum_congr rfl fun t _ => LinearMap.ext fun x => realize_of t _ x

/-- `HOM(A, N)` is `N` with its grading: an element of degree `t` of `N` is the value at `1`
of exactly one element of the part of degree `t` of `HOM(A, N)`. -/
theorem existsUnique_regular (N : GradedModuleCatB 𝒜) (t : ℤ) {y : N} (hy : y ∈ N.deg t) :
    ∃! f : gradedHom (regular 𝒜) N t, ((f : regular 𝒜 ⟶ N⟦-t⟧).1 (1 : A) : N) = y := by
  obtain ⟨f, hf, huniq⟩ := existsUnique_of_linearMap (M := regular 𝒜) (N := N) t
    (LinearMap.toSpanSingleton A N y) fun d (a : A) ha =>
      N.smul_mem (mem_regular_deg (A := A).1 ha) hy
  refine ⟨f, (hf (1 : A)).trans (one_smul A y), fun g hg => huniq g fun (a : A) => ?_⟩
  have h1 : ((g : regular 𝒜 ⟶ N⟦-t⟧).1 (a • (1 : A)) : N) =
      a • ((g : regular 𝒜 ⟶ N⟦-t⟧).1 (1 : A) : N) :=
    map_smul (g : regular 𝒜 ⟶ N⟦-t⟧).1 a (1 : A)
  rw [hg, smul_eq_mul, mul_one] at h1
  exact h1

/-- The value at `1` of an element of the part of degree `t` of `HOM(A, N)` is of degree
`t`. -/
theorem regular_apply_one_mem_deg (N : GradedModuleCatB 𝒜) {t : ℤ}
    (f : gradedHom (regular 𝒜) N t) :
    ((f : regular 𝒜 ⟶ N⟦-t⟧).1 (1 : A) : N) ∈ N.deg t := by
  have h := apply_mem_deg f (d := 0) (x := (1 : A))
    (mem_regular_deg (A := A).2 (SetLike.one_mem_graded 𝒜))
  rwa [zero_add] at h

end General

section KLR

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (KLRAlgebra.IsHomogeneous c Q)] (ν : Multiset I)

/-- For a graded module `N` over the Khovanov–Lauda–Rouquier algebra `R(ν)`, the space
`HOM(R(ν), N)` is `N` with its grading. -/
theorem existsUnique_regular_klr (N : GradedModuleCatB (KLRAlgebra.grading c Q ν)) (t : ℤ)
    {y : N} (hy : y ∈ N.deg t) :
    ∃! f : gradedHom (regular (KLRAlgebra.grading c Q ν)) N t,
      ((f : regular (KLRAlgebra.grading c Q ν) ⟶ N⟦-t⟧).1 (1 : KLRAlgebra Q ν) : N) = y :=
  existsUnique_regular N t hy

/-- Over the Khovanov–Lauda–Rouquier algebra `R(ν)`, every linear map from `R(ν)` to a graded
module `N` is the sum of the components of exactly one element of the direct sum of the parts
of `HOM(R(ν), N)`. -/
theorem realize_bijective_klr (N : GradedModuleCatB (KLRAlgebra.grading c Q ν)) :
    Function.Bijective (realize (regular (KLRAlgebra.grading c Q ν)) N) :=
  haveI : Module.Finite (KLRAlgebra Q ν) (regular (KLRAlgebra.grading c Q ν)) :=
    (isFGProjective_regular (𝒜 := KLRAlgebra.grading c Q ν)).1
  ⟨realize_injective, realize_surjective⟩

end KLR

section OneStrand

open KLRAlgebra

/-- Over the algebra `R(i)` of one strand with rational coefficients, in which the dot has
degree `2`, the space `HOM(R(i), R(i))` has an element of degree `2` that is not zero: the
multiplication by the dot. -/
theorem exists_ne_zero_deg_two_example :
    ∃ f : gradedHom
        (regular (grading (graphForm (⊥ : SimpleGraph (Fin 1)))
          (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 1))) ({0} : Multiset (Fin 1))))
        (regular (grading (graphForm (⊥ : SimpleGraph (Fin 1)))
          (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 1))) ({0} : Multiset (Fin 1)))) 2,
      f ≠ 0 := by
  obtain ⟨y, hy, hy0⟩ := exists_mem_grading_singleton_ne_zero
    (graphForm (⊥ : SimpleGraph (Fin 1))) (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 1))) 0
  have hc : graphForm (⊥ : SimpleGraph (Fin 1)) 0 0 = 2 := if_pos rfl
  rw [hc] at hy
  obtain ⟨f, hf, -⟩ := existsUnique_regular
    (regular (grading (graphForm (⊥ : SimpleGraph (Fin 1)))
      (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 1))) ({0} : Multiset (Fin 1)))) 2
    (y := y) (mem_regular_deg (A := KLRAlgebra (graphDatum (k := ℚ)
      (⊥ : SimpleGraph (Fin 1))) ({0} : Multiset (Fin 1))).2 hy)
  refine ⟨f, fun h0 => hy0 ?_⟩
  rw [← hf, h0]
  rfl

/-- Over the algebra `R(i)` of one strand with rational coefficients, the space
`HOM(R(i), R(i))` has no element of degree `-2` other than zero: the algebra has no element
of negative degree. -/
theorem eq_zero_deg_neg_two_example
    (f : gradedHom
      (regular (grading (graphForm (⊥ : SimpleGraph (Fin 1)))
        (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 1))) ({0} : Multiset (Fin 1))))
      (regular (grading (graphForm (⊥ : SimpleGraph (Fin 1)))
        (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 1))) ({0} : Multiset (Fin 1)))) (-2)) :
    f = 0 :=
  hom_regular_eq_zero (fun y hy => eq_zero_of_mem_grading_singleton_of_neg
    (c := graphForm (⊥ : SimpleGraph (Fin 1))) (Q := graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 1)))
    (0 : Fin 1) (by rw [show graphForm (⊥ : SimpleGraph (Fin 1)) 0 0 = 2 from if_pos rfl]; decide)
    (d := 0 - - -2) (by decide) hy) f

/-- Over the algebra `R(i)` of one strand with rational coefficients, the space
`HOM(R(i), R(i){2})` has no element of degree `-2` other than zero: such an element would send
`1` to an element of degree `-4` of `R(i)`. -/
theorem eq_zero_shift_deg_neg_two_example
    (f : gradedHom
      (regular (grading (graphForm (⊥ : SimpleGraph (Fin 1)))
        (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 1))) ({0} : Multiset (Fin 1))))
      ((regular (grading (graphForm (⊥ : SimpleGraph (Fin 1)))
        (graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 1))) ({0} : Multiset (Fin 1))))⟦(2 : ℤ)⟧)
      (-2)) :
    f = 0 :=
  hom_regular_eq_zero (fun y hy => eq_zero_of_mem_grading_singleton_of_neg
    (c := graphForm (⊥ : SimpleGraph (Fin 1))) (Q := graphDatum (k := ℚ) (⊥ : SimpleGraph (Fin 1)))
    (0 : Fin 1) (by rw [show graphForm (⊥ : SimpleGraph (Fin 1)) 0 0 = 2 from if_pos rfl]; decide)
    (d := 0 - - -2 - 2) (by decide) hy) f

end OneStrand

end GradedModuleCatB.GradedHomSanity

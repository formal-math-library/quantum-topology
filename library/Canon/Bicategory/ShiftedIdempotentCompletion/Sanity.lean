/-
Tests for the idempotent completion of the degree-preserving part of a graded 2-category.
-/
import Canon.Bicategory.ShiftedIdempotentCompletion
import Canon.Bicategory.Shifted.Sanity
import Canon.CategoryTheory.Bicategory.GradedIdempotentCompletion.Sanity

/-!
# Tests for the idempotent completion of the degree-preserving part

Let `B` be a graded bicategory with categories of 1-morphisms linear over `k`, and let `U` be
the bicategory `FormalSums (Shifted B)` of formal finite direct sums of shifted 1-morphisms.

* The completion is the idempotent completion with grading shifts of `U`: the comparison is the
  identity on objects, fully faithful on 2-morphisms and universal among functors to categories
  in which idempotents split.
* The categories of 1-morphisms of `U` and of the completion have finite direct sums; a
  1-morphism of `U` is the direct sum of its summands, its image in the completion is the direct
  sum of their images, and a 2-morphism between formal direct sums is a matrix of
  degree-preserving 2-morphisms.
* Every 1-morphism of the completion is a retract of the image of a formal direct sum, cut out
  by an idempotent 2-morphism; the idempotent of `x ⊕ x` that keeps the first summand cuts out
  the image of `x`.
* The shift translates every summand: the shift of the image of a shifted 1-morphism `x` is
  the image of its translate `x{s}`.
* The enriched hom between the images of `x = f{t}` and `y = g{t'}` is the module of all
  2-morphisms `f ⟶ g` of `B`, and its summand of degree `s` is the part of degree
  `t + s - t'`.
* For the polynomial ring `ℤ[X]`, graded by the degree: the enriched endomorphisms of the unit
  1-morphism form the whole polynomial ring, with `X` in degree `1` and nothing in negative
  degrees; the unit 1-morphism is not isomorphic to its shift; and the image of the formal
  direct sum `1 ⊕ 1{1}` is not isomorphic to that of `1 ⊕ 1`.
* For the 2-category `U` of Khovanov and Lauda for `sl₂` over the rational numbers: the dot is
  an enriched endomorphism of `E 1_{-1}` of degree `2`, and of no other degree.
-/

namespace ShiftedIdempotentCompletionSanity

open CategoryTheory Bicategory Idempotents LocalIdempotentCompletion

universe w v u

section Components

variable (k : Type*) [Ring k] (B : Type u) [Bicategory.{w, v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [Grading B]
  (hdeg : ∀ {a b : B} {f g : a ⟶ b} {n : ℤ} (r : k) {x : f ⟶ g},
    x ∈ Grading.deg f g n → r • x ∈ Grading.deg f g n)

/-- The comparison pseudofunctor: the first component of the completion. -/
noncomputable abbrev comparison :
    Pseudofunctor (FormalSums (Shifted B))
      (LocalIdempotentCompletion (FormalSums (Shifted B))) :=
  (Shifted.completeIdempotents k B @hdeg).1

variable {B}

/-- The grading shift by `s` of the 1-morphisms from `a` to `b` of the completion: the second
component of the completion. -/
noncomputable abbrev shift (a b : LocalIdempotentCompletion (FormalSums (Shifted B))) (s : ℤ) :
    (a ⟶ b) ⥤ (a ⟶ b) :=
  (Shifted.completeIdempotents k B @hdeg).2.1 a b s

/-- The enriched hom from `x` to `y`: the third component of the completion. -/
noncomputable abbrev enrichedHom {a b : LocalIdempotentCompletion (FormalSums (Shifted B))}
    (x y : a ⟶ b) : ModuleCat.{w} k :=
  (Shifted.completeIdempotents k B @hdeg).2.2 x y

/-- The summand of degree `s` of the enriched hom from `x` to `y`. -/
noncomputable abbrev enrichedHomDegree
    {a b : LocalIdempotentCompletion (FormalSums (Shifted B))} (x y : a ⟶ b) (s : ℤ) :
    Submodule k (enrichedHom k @hdeg x y) :=
  @gradedHomDegree k _ (FormalSums (Shifted B)) _ _ (Shifted.formalSumsHomLinear k B @hdeg)
    Shifted.formalSumsHomShift a b x y s

/-- The 1-morphism of the completion that a single shifted 1-morphism `x` gives: the image
under the comparison of the formal direct sum with the one summand `x`. -/
noncomputable abbrev single {a b : FormalSums (Shifted B)} (x : a.as ⟶ b.as) :
    (comparison k B @hdeg).obj a ⟶ (comparison k B @hdeg).obj b :=
  (comparison k B @hdeg).map (Shifted.oneSum x)

end Components

section General

open Limits

variable (k : Type*) [Ring k] {B : Type u} [Bicategory.{w, v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [Grading B]
  (hdeg : ∀ {a b : B} {f g : a ⟶ b} {n : ℤ} (r : k) {x : f ⟶ g},
    x ∈ Grading.deg f g n → r • x ∈ Grading.deg f g n)
  {a b : FormalSums (Shifted B)}

/-- The completion is the idempotent completion with grading shifts of the bicategory of formal
direct sums of shifted 1-morphisms, for its linear structure and its shifts. -/
theorem idempotentCompletion_eq :
    Shifted.completeIdempotents k B @hdeg =
      @gradedIdempotentCompletion k _ (FormalSums (Shifted B)) _ _
        (Shifted.formalSumsHomLinear k B @hdeg) Shifted.formalSumsHomShift :=
  rfl

/-- The comparison pseudofunctor takes an object to itself. -/
theorem comparison_obj_as (a : FormalSums (Shifted B)) :
    ((comparison k B @hdeg).obj a).as = a :=
  rfl

/-- The comparison pseudofunctor takes a formal direct sum `F` of shifted 1-morphisms to the
pair of `F` and its identity. -/
theorem comparison_map_X_p (F : a ⟶ b) :
    ((comparison k B @hdeg).map F).X = F ∧ ((comparison k B @hdeg).map F).p = 𝟙 F :=
  ⟨rfl, rfl⟩

/-- The image of a matrix of 2-morphisms between formal direct sums has the same entries, and
the underlying 2-morphism of `B` of an entry is that of the matrix. -/
theorem comparison_map₂_f_apply_val {F G : a ⟶ b} (η : F ⟶ G) (i : F.ι) (j : G.ι) :
    (((comparison k B @hdeg).map₂ η).f i j).1 = (η i j).1 :=
  rfl

/-- The comparison pseudofunctor is fully faithful on 2-morphisms: between the images of two
formal direct sums, the 2-morphisms of the completion are the matrices of degree-preserving
2-morphisms of `B`. -/
theorem comparison_map₂_bijective (F G : a ⟶ b) :
    Function.Bijective fun η : F ⟶ G => (comparison k B @hdeg).map₂ η :=
  ⟨fun _ _ h => congrArg Karoubi.Hom.f h, fun φ => ⟨φ.f, Karoubi.Hom.ext rfl⟩⟩

/-- Idempotent 2-morphisms of the completion split. -/
theorem isIdempotentComplete_hom (a b : FormalSums (Shifted B)) :
    IsIdempotentComplete ((comparison k B @hdeg).obj a ⟶ (comparison k B @hdeg).obj b) :=
  inferInstance

/-- The comparison is universal among functors to categories in which idempotents split:
restriction along it is an equivalence from the functors on the 1-morphisms of the completion to
the functors on the formal direct sums of shifted 1-morphisms. -/
theorem whiskeringLeft_mapFunctor_isEquivalence (a b : FormalSums (Shifted B)) (D : Type*)
    [Category D] [IsIdempotentComplete D] :
    ((Functor.whiskeringLeft (a ⟶ b)
      ((comparison k B @hdeg).obj a ⟶ (comparison k B @hdeg).obj b) D).obj
        ((comparison k B @hdeg).mapFunctor a b)).IsEquivalence :=
  inferInstanceAs ((Functor.whiskeringLeft (a ⟶ b) (Karoubi (a ⟶ b)) D).obj
    (toKaroubi (a ⟶ b))).IsEquivalence

/-- The categories of 1-morphisms of the completion have finite direct sums: the completion is
additive, as the 2-category of the source is. -/
theorem hasFiniteBiproducts_hom (a b : FormalSums (Shifted B)) :
    HasFiniteBiproducts ((comparison k B @hdeg).obj a ⟶ (comparison k B @hdeg).obj b) :=
  inferInstanceAs (HasFiniteBiproducts (Karoubi (a ⟶ b)))

/-- A formal direct sum of shifted 1-morphisms is the direct sum of its summands, among the
1-morphisms from `a` to `b` of the degree-preserving part. -/
theorem nonempty_iso_biproduct_oneSum (F : a ⟶ b) :
    Nonempty (F ≅ ⨁ fun i : F.ι => (Shifted.oneSum (F.X i) : a ⟶ b)) :=
  ⟨Mat_.isoBiproductEmbedding F⟩

/-- The 2-morphisms between the formal direct sums with the one summand `x` and the one summand
`y` are the degree-preserving 2-morphisms from `x` to `y`. -/
theorem oneSum_hom_apply_bijective (x y : a.as ⟶ b.as) :
    Function.Bijective fun η : (Shifted.oneSum x : a ⟶ b) ⟶ Shifted.oneSum y =>
      η PUnit.unit PUnit.unit :=
  ⟨fun _ _ h => Mat_.hom_ext _ _ fun _ _ => h, fun θ => ⟨fun _ _ => θ, rfl⟩⟩

/-- A 2-morphism of the completion from the image of a formal direct sum `F` to the image of a
single shifted 1-morphism `y` is a family of degree-preserving 2-morphisms from the summands of
`F` to `y`, in exactly one way: the image of `F` has the universal property of the direct sum
of the images of its summands. -/
theorem hom_comparison_map_single_bijective (F : a ⟶ b) (y : a.as ⟶ b.as) :
    Function.Bijective fun (φ : (comparison k B @hdeg).map F ⟶ single k @hdeg y) (i : F.ι) =>
      φ.f i PUnit.unit :=
  ⟨fun _ _ h => Karoubi.Hom.ext (Mat_.hom_ext _ _ fun i _ => congrFun h i),
    fun θ => ⟨(comparison k B @hdeg).map₂ fun i _ => θ i, rfl⟩⟩

/-- The image in the completion of a formal direct sum of shifted 1-morphisms is the direct sum
of the images of its summands. -/
theorem nonempty_comparison_map_iso_biproduct (F : a ⟶ b) :
    haveI := hasFiniteBiproducts_hom k @hdeg a b
    Nonempty ((comparison k B @hdeg).map F ≅ ⨁ fun i : F.ι => single k @hdeg (F.X i)) :=
  haveI := hasFiniteBiproducts_hom k @hdeg a b
  ⟨(toKaroubi (a ⟶ b)).mapIso (Mat_.isoBiproductEmbedding F) ≪≫
    (toKaroubi (a ⟶ b)).mapBiproduct fun i : F.ι => (Shifted.oneSum (F.X i) : a ⟶ b)⟩

/-- Every 1-morphism `(F, e)` of the completion is a retract of the image of the formal direct
sum `F`, and the composite the other way is the image of the idempotent `e`: the 1-morphisms
of the completion are the images of the idempotent 2-morphisms of formal direct sums. -/
theorem exists_retract (x : (comparison k B @hdeg).obj a ⟶ (comparison k B @hdeg).obj b) :
    ∃ (i : x ⟶ (comparison k B @hdeg).map x.X) (r : (comparison k B @hdeg).map x.X ⟶ x),
      i ≫ r = 𝟙 x ∧ r ≫ i = (comparison k B @hdeg).map₂ x.p :=
  letI := Shifted.formalSumsHomLinear k B @hdeg
  letI := Shifted.formalSumsHomShift (B := B)
  GradedIdempotentCompletionSanity.exists_retract k x

/-- On the formal direct sum `x ⊕ x` of two copies of a shifted 1-morphism, the matrix with
the identity in the first diagonal place and zero elsewhere is an idempotent 2-morphism, and
the 1-morphism of the completion that it defines is isomorphic to the image of `x`: the
completion splits a formal direct sum by its idempotents. -/
theorem exists_idem_iso_single (x : a.as ⟶ b.as) :
    ∃ (e : (Mat_.mk Bool fun _ => x : a ⟶ b) ⟶ Mat_.mk Bool fun _ => x) (he : e ≫ e = e),
      (∀ i j, e i j = if i = true ∧ j = true then 𝟙 x else 0) ∧
        Nonempty ((⟨Mat_.mk Bool fun _ => x, e, he⟩ :
          (comparison k B @hdeg).obj a ⟶ (comparison k B @hdeg).obj b) ≅ single k @hdeg x) := by
  let F : a ⟶ b := Mat_.mk Bool fun _ => x
  let ι : (Shifted.oneSum x : a ⟶ b) ⟶ F := fun _ j => if j = true then 𝟙 x else 0
  let π : F ⟶ (Shifted.oneSum x : a ⟶ b) := fun i _ => if i = true then 𝟙 x else 0
  have hιπ : ι ≫ π = 𝟙 (Shifted.oneSum x : a ⟶ b) := by
    refine Mat_.hom_ext _ _ fun i j => ?_
    rw [Mat_.comp_apply, Fintype.sum_bool, Mat_.id_apply_self]
    simp [ι, π]
  have he : (π ≫ ι) ≫ π ≫ ι = π ≫ ι := by
    rw [Category.assoc, ← Category.assoc ι, hιπ, Category.id_comp]
  refine ⟨π ≫ ι, he, fun i j => ?_, ⟨
    { hom := ⟨π, by
        change (π ≫ ι) ≫ π ≫ 𝟙 (Shifted.oneSum x : a ⟶ b) = π
        rw [Category.comp_id, Category.assoc, hιπ, Category.comp_id]⟩
      inv := ⟨ι, by
        change 𝟙 (Shifted.oneSum x : a ⟶ b) ≫ ι ≫ π ≫ ι = ι
        rw [Category.id_comp, ← Category.assoc, hιπ, Category.id_comp]⟩
      hom_inv_id := Karoubi.Hom.ext rfl
      inv_hom_id := Karoubi.Hom.ext hιπ }⟩⟩
  rw [Mat_.comp_apply, Fintype.sum_unique]
  cases i <;> cases j <;> simp [ι, π]

/-- The shift by `s` of the image of a formal direct sum translates every summand by `s`. -/
theorem shift_obj_comparison_map_X (F : a ⟶ b) (s : ℤ) :
    ((shift k @hdeg ((comparison k B @hdeg).obj a) ((comparison k B @hdeg).obj b) s).obj
        ((comparison k B @hdeg).map F)).X =
      (Mat_.mk F.ι fun i => Shifted.translate (F.X i) s : a ⟶ b) :=
  rfl

/-- The shift by `s` of the image of a shifted 1-morphism `x` is the image of its translate
`x{s}`. -/
theorem shift_obj_single (x : a.as ⟶ b.as) (s : ℤ) :
    (shift k @hdeg ((comparison k B @hdeg).obj a) ((comparison k B @hdeg).obj b) s).obj
        (single k @hdeg x) = single k @hdeg (Shifted.translate x s) :=
  letI := Shifted.formalSumsHomLinear k B @hdeg
  letI := Shifted.formalSumsHomShift (B := B)
  GradedIdempotentCompletionSanity.shift_obj_comparison_map k s (Shifted.oneSum x : a ⟶ b)

/-- The shift by `0` of the completion is isomorphic to the identity. -/
theorem nonempty_shift_zero_iso (a b : LocalIdempotentCompletion (FormalSums (Shifted B))) :
    Nonempty (shift k @hdeg a b 0 ≅ 𝟭 (a ⟶ b)) :=
  letI := Shifted.formalSumsHomLinear k B @hdeg
  letI := Shifted.formalSumsHomShift (B := B)
  GradedIdempotentCompletionSanity.nonempty_shift_zero_iso k a b

/-- The shift by `s + t` of the completion is isomorphic to the shift by `s` followed by the
shift by `t`. -/
theorem nonempty_shift_add_iso (a b : LocalIdempotentCompletion (FormalSums (Shifted B)))
    (s t : ℤ) :
    Nonempty (shift k @hdeg a b (s + t) ≅ shift k @hdeg a b s ⋙ shift k @hdeg a b t) :=
  letI := Shifted.formalSumsHomLinear k B @hdeg
  letI := Shifted.formalSumsHomShift (B := B)
  GradedIdempotentCompletionSanity.nonempty_shift_add_iso k a b s t

/-- The enriched hom is the direct sum of its summands. -/
theorem isInternal_enrichedHomDegree
    {a b : LocalIdempotentCompletion (FormalSums (Shifted B))} (x y : a ⟶ b) :
    DirectSum.IsInternal (enrichedHomDegree k @hdeg x y) :=
  letI := Shifted.formalSumsHomLinear k B @hdeg
  letI := Shifted.formalSumsHomShift (B := B)
  GradedIdempotentCompletionSanity.isInternal_gradedHomDegree k x y

/-- The enriched hom between the images of two shifted 1-morphisms `x = f{t}` and `y = g{t'}`
is the module of all 2-morphisms `f ⟶ g` of `B`, by a linear isomorphism under which the summand
of degree `s` is the part of the 2-morphisms that are homogeneous of degree `t + s - t'`: the
completion recovers the graded 2-morphisms of `B` from its degree-preserving part. -/
theorem exists_enrichedHom_linearEquiv (x y : a.as ⟶ b.as) :
    ∃ e : enrichedHom k @hdeg (single k @hdeg x) (single k @hdeg y) ≃ₗ[k] (x.hom ⟶ y.hom),
      ∀ (s : ℤ) (η : x.hom ⟶ y.hom),
        η ∈ Grading.deg x.hom y.hom (x.shift + s - y.shift) ↔
          ∃ φ ∈ enrichedHomDegree k @hdeg (single k @hdeg x) (single k @hdeg y) s,
            e φ = η := by
  let _ := Shifted.formalSumsHomLinear k B @hdeg
  let _ := Shifted.formalSumsHomShift (B := B)
  let X := (GradedIdempotentCompletionSanity.comparison k (FormalSums (Shifted B))).map
    (Shifted.oneSum x : a ⟶ b)
  let Y := (GradedIdempotentCompletionSanity.comparison k (FormalSums (Shifted B))).map
    (Shifted.oneSum y : a ⟶ b)
  let D : ℤ → Type w := fun s =>
    ((LocalIdempotentCompletion.shiftFunctor _ _ s).obj X ⟶ Y)
  let π : ∀ s, D s →ₗ[k] (x.hom ⟶ y.hom) := fun s =>
    { toFun := fun ψ => (ψ.f PUnit.unit PUnit.unit).1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ρ : ∀ s, D s →+ (Shifted.translate x s ⟶ y) := fun s =>
    { toFun := fun ψ => ψ.f PUnit.unit PUnit.unit
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let e₀ : DirectSum ℤ D →ₗ[k] (x.hom ⟶ y.hom) := DirectSum.toModule k ℤ _ π
  have hρ : ∀ s, Function.Bijective (ρ s) := fun s =>
    (oneSum_hom_apply_bijective (a := a) (b := b) (Shifted.translate x s) y).comp
      (GradedIdempotentCompletionSanity.hom_shift_comparison_bijective k
        (Shifted.oneSum x : a ⟶ b) (Shifted.oneSum y) s)
  have hcomp : e₀.toAddMonoidHom = (Shifted.enrichedHom x y).comp (DirectSum.map ρ) :=
    DirectSum.addHom_ext fun s ψ => by
      change e₀ (DirectSum.lof k ℤ D s ψ) =
        Shifted.enrichedHom x y (DirectSum.map ρ (.of D s ψ))
      rw [DirectSum.toModule_lof, DirectSum.map_of, Shifted.enrichedHom_of]
      rfl
  have hbij : Function.Bijective e₀ := by
    have h1 : (e₀ : DirectSum ℤ D → (x.hom ⟶ y.hom)) =
        Shifted.enrichedHom x y ∘ DirectSum.map ρ := by
      funext m
      exact DFunLike.congr_fun hcomp m
    rw [h1]
    exact (Shifted.enrichedHom_bijective x y).comp
      ⟨(DirectSum.map_injective ρ).2 fun s => (hρ s).1,
        (DirectSum.map_surjective ρ).2 fun s => (hρ s).2⟩
  refine ⟨LinearEquiv.ofBijective e₀ hbij, fun s η => ⟨fun hη => ?_, ?_⟩⟩
  · obtain ⟨ψ, hψ⟩ := (hρ s).2 ⟨η, hη⟩
    refine ⟨DirectSum.lof k ℤ D s ψ, ⟨ψ, rfl⟩, ?_⟩
    change e₀ (DirectSum.lof k ℤ D s ψ) = η
    rw [DirectSum.toModule_lof]
    exact congrArg Subtype.val hψ
  · rintro ⟨_, ⟨ψ, rfl⟩, rfl⟩
    have h : e₀ (DirectSum.lof k ℤ D s ψ) = (ψ.f PUnit.unit PUnit.unit).1 :=
      DirectSum.toModule_lof k (φ := π) s ψ
    change e₀ (DirectSum.lof k ℤ D s ψ) ∈ _
    rw [h]
    exact (ψ.f PUnit.unit PUnit.unit).2

end General

section Poly

attribute [local instance] polyGrading

/-- The homogeneous parts of the polynomial ring `ℤ[X]` are closed under the multiplication by
integers. -/
theorem poly_smul_mem {a b : RingBicat (AddMonoidAlgebra ℤ ℕ)} {f g : a ⟶ b} {n : ℤ}
    (r : ℤ) {x : f ⟶ g} (h : x ∈ Grading.deg f g n) : r • x ∈ Grading.deg f g n :=
  AddSubgroup.zsmul_mem _ h r

/-- The object of the degree-preserving part for the one-object bicategory of the polynomial
ring `ℤ[X]`, graded by the degree. -/
def polyPoint : FormalSums (Shifted (RingBicat (AddMonoidAlgebra ℤ ℕ))) :=
  FormalSums.of ⟨RingBicat.star _⟩

/-- The object of the completion for the one-object bicategory of the polynomial ring `ℤ[X]`,
graded by the degree. -/
noncomputable def polyStar :
    LocalIdempotentCompletion (FormalSums (Shifted (RingBicat (AddMonoidAlgebra ℤ ℕ)))) :=
  (comparison ℤ (RingBicat (AddMonoidAlgebra ℤ ℕ)) @poly_smul_mem).obj polyPoint

/-- The unit 1-morphism with the shift `t`, as a 1-morphism of the completion. -/
noncomputable def polyOne (t : ℤ) : polyStar ⟶ polyStar :=
  single ℤ @poly_smul_mem (a := polyPoint) (b := polyPoint)
    (Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) t)

/-- The formal direct sum `1{t true} ⊕ 1{t false}` of two shifts of the unit 1-morphism, as a
1-morphism of the completion. -/
noncomputable def polySum (t : Bool → ℤ) : polyStar ⟶ polyStar :=
  (comparison ℤ (RingBicat (AddMonoidAlgebra ℤ ℕ)) @poly_smul_mem).map
    (Mat_.mk Bool fun i => Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) (t i) :
      polyPoint ⟶ polyPoint)

/-- The shift by `s` of the unit 1-morphism with the shift `t` is the unit 1-morphism with the
shift `t + s`. -/
theorem shift_obj_polyOne (t s : ℤ) :
    (shift ℤ @poly_smul_mem polyStar polyStar s).obj (polyOne t) = polyOne (t + s) :=
  shift_obj_single ℤ @poly_smul_mem _ s

/-- The enriched hom from the unit 1-morphism with the shift `t` to the one with the shift `t'`
is the whole polynomial ring, up to a linear isomorphism: every polynomial is a sum of
degree-preserving 2-morphisms from the translates. -/
theorem nonempty_enrichedHom_polyOne_linearEquiv (t t' : ℤ) :
    Nonempty (enrichedHom ℤ @poly_smul_mem (polyOne t) (polyOne t') ≃ₗ[ℤ]
      AddMonoidAlgebra ℤ ℕ) := by
  obtain ⟨e, -⟩ := exists_enrichedHom_linearEquiv ℤ @poly_smul_mem (a := polyPoint)
    (b := polyPoint) (Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) t)
    (Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) t')
  exact ⟨e.toAddEquiv.toIntLinearEquiv⟩

/-- The summand of degree `s` of the enriched hom from the unit 1-morphism with the shift `t` to
the one with the shift `t'` vanishes exactly when `t + s < t'`: it consists of the polynomials
that are homogeneous of degree `t + s - t'`. -/
theorem enrichedHomDegree_polyOne_eq_bot_iff (t t' s : ℤ) :
    enrichedHomDegree ℤ @poly_smul_mem (polyOne t) (polyOne t') s = ⊥ ↔ t + s < t' := by
  obtain ⟨e, he⟩ := exists_enrichedHom_linearEquiv ℤ @poly_smul_mem (a := polyPoint)
    (b := polyPoint) (Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) t)
    (Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) t')
  constructor
  · intro h
    by_contra hlt
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ t + s - t' by omega)
    obtain ⟨φ, hφ, hφ1⟩ := (he s (RingBicat.cell (AddMonoidAlgebra.single n 1))).1 (by
      have h1 := AddMonoidAlgebra.single_mem_gradeBy (Nat.castAddMonoidHom ℤ) n (1 : ℤ)
      rw [Nat.coe_castAddMonoidHom, ← hn] at h1
      exact h1)
    have hφ0 : φ = 0 := (Submodule.mem_bot ℤ).1 (h.le hφ)
    rw [hφ0, map_zero] at hφ1
    have h1 : (0 : AddMonoidAlgebra ℤ ℕ) = AddMonoidAlgebra.single n 1 := hφ1
    have h2 := congrArg (fun p : AddMonoidAlgebra ℤ ℕ => p.coeff n) h1
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h2
    exact zero_ne_one h2
  · intro hlt
    rw [eq_bot_iff]
    intro φ hφ
    have h1 := (he s (e φ)).2 ⟨φ, hφ, rfl⟩
    have h2 : e φ = 0 :=
      RingBicat.eq_zero_of_mem_polyGrading_deg (n := t + s - t') (by omega) (e φ) h1
    exact (Submodule.mem_bot ℤ).2 (e.map_eq_zero_iff.1 h2)

/-- The variable `X` is an enriched endomorphism of degree `1` of the unit 1-morphism: the
summand of degree `1` is not zero. -/
theorem enrichedHomDegree_polyOne_one_ne_bot :
    enrichedHomDegree ℤ @poly_smul_mem (polyOne 0) (polyOne 0) 1 ≠ ⊥ := fun h =>
  absurd ((enrichedHomDegree_polyOne_eq_bot_iff 0 0 1).1 h) (by decide)

/-- The unit 1-morphism has no enriched endomorphism of negative degree. -/
theorem enrichedHomDegree_polyOne_neg_eq_bot (s : ℤ) (hs : s < 0) :
    enrichedHomDegree ℤ @poly_smul_mem (polyOne 0) (polyOne 0) s = ⊥ :=
  (enrichedHomDegree_polyOne_eq_bot_iff 0 0 s).2 (by omega)

/-- There is a non-zero 2-morphism of the completion from the shift by `1` of the unit
1-morphism to the unit 1-morphism: the variable `X`. -/
theorem exists_hom_shift_polyOne_ne_zero :
    ∃ ψ : (shift ℤ @poly_smul_mem polyStar polyStar 1).obj (polyOne 0) ⟶ polyOne 0,
      ψ ≠ 0 := by
  obtain ⟨η, hη⟩ := poly_shift_exists_ne_zero
  rw [shift_obj_polyOne]
  refine ⟨(comparison ℤ (RingBicat (AddMonoidAlgebra ℤ ℕ)) @poly_smul_mem).map₂
    (show (Shifted.oneSum (Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) (0 + 1)) :
        polyPoint ⟶ polyPoint) ⟶
      Shifted.oneSum (Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) 0) from
        fun _ _ => η), fun h => hη ?_⟩
  exact congrFun (congrFun (congrArg Karoubi.Hom.f h) PUnit.unit) PUnit.unit

/-- The unit 1-morphisms with different shifts are not isomorphic in the completion: the
2-morphisms of the completion preserve the degree. -/
theorem nonempty_polyOne_iso_iff (t t' : ℤ) : Nonempty (polyOne t ≅ polyOne t') ↔ t = t' := by
  constructor
  · rintro ⟨e⟩
    by_contra h
    exact (poly_shift_mat_isEmpty_iso t t' h).false
      { hom := e.hom.f
        inv := e.inv.f
        hom_inv_id := congrArg Karoubi.Hom.f e.hom_inv_id
        inv_hom_id := congrArg Karoubi.Hom.f e.inv_hom_id }
  · rintro rfl
    exact ⟨Iso.refl _⟩

/-- The direct sum `1{t true} ⊕ 1{t false}` is the direct sum, in the completion, of the two
shifts of the unit 1-morphism. -/
theorem nonempty_polySum_iso_biproduct (t : Bool → ℤ) :
    haveI : Limits.HasFiniteBiproducts (polyStar ⟶ polyStar) :=
      hasFiniteBiproducts_hom ℤ @poly_smul_mem polyPoint polyPoint
    Nonempty (polySum t ≅ ⨁ fun i : Bool => polyOne (t i)) :=
  nonempty_comparison_map_iso_biproduct ℤ @poly_smul_mem _

/-- The direct sums `1 ⊕ 1` and `1{1} ⊕ 1` are not isomorphic in the completion: a 2-morphism
from the first to the second has the entries zero that go to the summand `1{1}`, since they
would be polynomials of degree `-1`. -/
theorem isEmpty_polySum_iso :
    IsEmpty (polySum (fun _ => 0) ≅ polySum fun i => if i then 1 else 0) :=
  ⟨fun e => poly_shift_mat_isEmpty_iso_sum.false
    { hom := e.hom.f
      inv := e.inv.f
      hom_inv_id := congrArg Karoubi.Hom.f e.hom_inv_id
      inv_hom_id := congrArg Karoubi.Hom.f e.inv_hom_id }⟩

/-- A 2-morphism of the completion from `1 ⊕ 1{1}` to the unit 1-morphism is a pair of
polynomials, homogeneous of degree `0` and of degree `1`: for the integer `c`, the pair of the
constant `c` and of `c X` is one. -/
theorem exists_hom_polySum_polyOne (c : ℤ) :
    ∃ φ : polySum (fun i => if i then 0 else 1) ⟶ polyOne 0,
      (φ.f true PUnit.unit).1 = RingBicat.cell (AddMonoidAlgebra.single 0 c) ∧
        (φ.f false PUnit.unit).1 = RingBicat.cell (AddMonoidAlgebra.single 1 c) := by
  obtain ⟨φ, hφ⟩ := (hom_comparison_map_single_bijective ℤ @poly_smul_mem
    (Mat_.mk Bool fun i => Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ))
      (if i then 0 else 1) : polyPoint ⟶ polyPoint)
    (Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) 0)).2 fun i =>
      match i with
      | true => ⟨RingBicat.cell (AddMonoidAlgebra.single 0 c),
          AddMonoidAlgebra.single_mem_gradeBy (Nat.castAddMonoidHom ℤ) 0 c⟩
      | false => ⟨RingBicat.cell (AddMonoidAlgebra.single 1 c),
          AddMonoidAlgebra.single_mem_gradeBy (Nat.castAddMonoidHom ℤ) 1 c⟩
  exact ⟨φ, congrArg Subtype.val (congrFun hφ true), congrArg Subtype.val (congrFun hφ false)⟩

/-- Every 2-morphism of the completion from the unit 1-morphism to `1{1} ⊕ 1{2}` is zero: its
entries would be polynomials of degrees `-1` and `-2`. -/
theorem hom_polyOne_polySum_eq_zero
    (φ : polyOne 0 ⟶ polySum fun i => if i then 1 else 2) : φ = 0 :=
  Karoubi.Hom.ext (Mat_.hom_ext _ _ fun _ j => by
    cases j
    · exact poly_shift_eq_zero 0 2 (by decide) (φ.f PUnit.unit false)
    · exact poly_shift_eq_zero 0 1 (by decide) (φ.f PUnit.unit true))

end Poly

section KacMoody

attribute [local instance] kacMoodySl2Grading

/-- The homogeneous parts of the 2-morphisms of the 2-category `U` of Khovanov and Lauda for
`sl₂` over the rational numbers are closed under the multiplication by rational numbers. -/
theorem kacMoody_sl2_smul_mem
    {a b : KacMoody.U ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
      (fun _ _ => 1)} {f g : a ⟶ b} {n : ℤ} (r : ℚ) {x : f ⟶ g}
    (h : x ∈ Grading.deg f g n) : r • x ∈ Grading.deg f g n :=
  Submodule.smul_mem _ r h

/-- The image in the completion of the 1-morphism `E 1_{-1}` of the 2-category `U` of Khovanov
and Lauda for `sl₂` over the rational numbers, without shift. -/
noncomputable abbrev kacMoodyE :=
  single ℚ @kacMoody_sl2_smul_mem (a := FormalSums.of ⟨_⟩) (b := FormalSums.of ⟨_⟩)
    (Shifted.shift (KacMoody.U.E ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (fun _ _ => 0) (fun _ _ => 1) () (-1) (-1 + 2) rfl) 0)

/-- For the 2-category `U` of Khovanov and Lauda for `sl₂` over the rational numbers, the
enriched endomorphisms of the image of `E 1_{-1}` in the completion are all the 2-endomorphisms
of `E 1_{-1}`, and the dot, a generating 2-morphism of degree `2`, lies in the summand of degree
`s` exactly for `s = 2`. -/
theorem kacMoody_sl2_dot_mem_enrichedHomDegree_iff :
    ∃ e : enrichedHom ℚ @kacMoody_sl2_smul_mem kacMoodyE kacMoodyE ≃ₗ[ℚ]
        (KacMoody.U.E ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
            (fun _ _ => 0) (fun _ _ => 1) () (-1) (-1 + 2) rfl ⟶
          KacMoody.U.E ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
            (fun _ _ => 0) (fun _ _ => 1) () (-1) (-1 + 2) rfl),
      ∀ s : ℤ,
        (∃ φ ∈ enrichedHomDegree ℚ @kacMoody_sl2_smul_mem kacMoodyE kacMoodyE s,
          e φ = KacMoody.U.dot ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
            (fun _ _ => 0) (fun _ _ => 1) () (-1)) ↔ s = 2 := by
  obtain ⟨e, he⟩ := exists_enrichedHom_linearEquiv ℚ @kacMoody_sl2_smul_mem
    (a := FormalSums.of ⟨_⟩) (b := FormalSums.of ⟨_⟩)
    (Shifted.shift (KacMoody.U.E ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (fun _ _ => 0) (fun _ _ => 1) () (-1) (-1 + 2) rfl) 0)
    (Shifted.shift (KacMoody.U.E ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (fun _ _ => 0) (fun _ _ => 1) () (-1) (-1 + 2) rfl) 0)
  refine ⟨e, fun s => (he s _).symm.trans
    ((KacMoody.Sanity.U_dot_mem_deg_iff (0 + s - 0)).trans ⟨fun h => ?_, fun h => ?_⟩)⟩
  · omega
  · omega

end KacMoody

end ShiftedIdempotentCompletionSanity

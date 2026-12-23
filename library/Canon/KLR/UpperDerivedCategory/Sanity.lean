import Canon.KLR.UpperDerivedCategory
import Canon.Lemmas.KLR.UpperDerivedCategory

/-!
# Tests for the finite-dimensional modules over a tensor product algebra and their derived category

Throughout, `T^λ_ν = KLR.TensorProductAlgebra Q lam ν` is a block of Webster's tensor product
algebra over a field `k`, and `T = T^λ_0` is the block without black strands, which is `k`
in degree `0`.

* The category `V^λ_α`: a graded module is an object exactly when it has finite dimension
  over `k`; the objects are finitely generated, and every finitely generated graded module is
  an object when the block is finite-dimensional; the morphisms are exactly the linear maps
  that preserve the degree, and forgetting the grading is faithful. The block `T` and its
  shifts are objects over `T`, and the free module of countably infinite rank is not. For one
  red strand of weight `λ` and one black strand with label `i`, the block `k[y]/(y^n)`,
  `n = λ^i`, is an object of dimension `n`.
* The complexes of `C↑`: the differentials raise the homological degree; for an object `S`
  concentrated in degree `0` and not zero, the complex `⋯ → S{4} → S{2} → S → 0 → ⋯` with
  zero differentials and `S{-2i}` in homological degree `i ≤ 0` lies in `C↑` although
  infinitely many of its terms are not zero; the complex with `S` in every degree `i ≤ 0` does
  not, and neither does the complex with `S` in every degree.
* The derived category: its objects are the complexes of `C↑`; a morphism of complexes becomes
  an isomorphism exactly when it is a quasi-isomorphism; the functor from the complexes is
  universal among the functors that invert the quasi-isomorphisms; complexes that are
  isomorphic in the derived category have isomorphic cohomology modules; a complex without
  cohomology is isomorphic to the zero complex, and a complex with a nonzero object in one
  degree and zero elsewhere is not.
* The example of the source: for one red strand of weight two and one black strand the block
  is `k[y]/(y²)`; its trivial module `k` is an object concentrated in degree `0`, and the
  complex `⋯ → k{4} → k{2} → k → 0 → ⋯` with zero differentials lies in `C↑`.
-/

namespace KLR.UpperDerivedCategorySanity

open CategoryTheory Limits GradedModuleCatB
open TensorProductAlgebra (FMod upperComplexes upperQuasiIso UpperDerivedCategory grading
  regularZero freeCountable)

universe u v w w'

section General

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ) (d : I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ} (lam : Fin l → I → ℕ) (ν : Multiset I)
  [Fact (KLRAlgebra.IsHomogeneous c Q)] [Fact (∀ i, c i i = 2 * d i)]

/-! ### The category `V^λ_α` -/

section Modules

/-- A graded module over `T^λ_ν` is the module of an object of `V^λ_α` exactly when it has
finite dimension over `k`. -/
theorem exists_obj_iff (M : GradedModuleCatB (grading c d Q lam ν)) :
    (∃ X : FMod c d Q lam ν, X.obj = M) ↔
      Module.Finite k (RestrictScalars k (TensorProductAlgebra Q lam ν) M) :=
  ⟨fun ⟨X, hX⟩ => hX ▸ X.property, fun h => ⟨⟨M, h⟩, rfl⟩⟩

/-- The module of an object of `V^λ_α` is finitely generated over `T^λ_ν`. -/
theorem finite_obj (M : FMod c d Q lam ν) : Module.Finite (TensorProductAlgebra Q lam ν) M.obj :=
  finite_of_isFiniteDimensional M.property

/-- When the block `T^λ_ν` has finite dimension, every finitely generated graded module over
it is the module of an object of `V^λ_α`. -/
theorem exists_obj_of_finite [Module.Finite k (TensorProductAlgebra Q lam ν)]
    (M : GradedModuleCatB (grading c d Q lam ν))
    (hM : Module.Finite (TensorProductAlgebra Q lam ν) M) : ∃ X : FMod c d Q lam ν, X.obj = M :=
  ⟨⟨M, isFiniteDimensional_of_finite M hM⟩, rfl⟩

/-- A morphism of `V^λ_α` preserves the degree. -/
theorem hom_apply_mem_deg {M N : FMod c d Q lam ν} (f : M ⟶ N) {n : ℤ} {x : M.obj}
    (hx : x ∈ M.obj.deg n) : f.hom.1 x ∈ N.obj.deg n :=
  f.hom.2 n x hx

/-- Every homomorphism of modules that preserves the degree is the linear map of exactly one
morphism of `V^λ_α`. -/
theorem existsUnique_hom_of_linearMap {M N : FMod c d Q lam ν}
    (g : M.obj →ₗ[TensorProductAlgebra Q lam ν] N.obj)
    (hg : ∀ (n : ℤ) (x : M.obj), x ∈ M.obj.deg n → g x ∈ N.obj.deg n) :
    ∃! f : M ⟶ N, f.hom.1 = g := by
  refine ⟨⟨⟨g, hg⟩⟩, rfl, fun f hf => ?_⟩
  cases f with | mk f =>
  cases f with | mk f hf' =>
  cases hf
  rfl

/-- The functor that forgets the grading sends a morphism of `V^λ_α` to its linear map. -/
theorem forget_map_hom {M N : FMod c d Q lam ν} (f : M ⟶ N) :
    ((FMod.forget c d Q lam ν).map f).hom = f.hom.1 :=
  rfl

/-- The functor that forgets the grading sends different morphisms of `V^λ_α` to different
linear maps. -/
theorem forget_map_injective {M N : FMod c d Q lam ν} :
    Function.Injective fun f : M ⟶ N => ((FMod.forget c d Q lam ν).map f).hom := by
  intro f g h
  cases f with | mk f =>
  cases g with | mk g =>
  cases f with | mk f hf =>
  cases g with | mk g hg =>
  have h' : f = g := h
  subst h'
  rfl

/-- The shift `M{a}` of an object of `V^λ_α` is an object of `V^λ_α`. -/
theorem exists_obj_shift (M : FMod c d Q lam ν) (a : ℤ) :
    ∃ X : FMod c d Q lam ν, X.obj = M.obj.shift a :=
  ⟨fdShift M a, rfl⟩

/-- The block `T = T^λ_0` without black strands, as a module over itself, is an object of
`V^λ_α`; it is concentrated in degree `0`, and it is not zero there. -/
theorem exists_obj_regular :
    ∃ X : FMod c d Q lam 0, X.obj = regular (grading c d Q lam (0 : Multiset I)) ∧
      ∀ j : ℤ, X.obj.deg j = ⊥ ↔ j ≠ 0 :=
  ⟨regularZero c d Q lam, rfl, fun _ =>
    ⟨fun h hj => TensorProductAlgebra.regularZero_deg_zero_ne_bot c d Q lam (hj ▸ h),
      TensorProductAlgebra.regularZero_deg_of_ne c d Q lam⟩⟩

/-- For one red strand of weight `λ` and one black strand with label `i`, the block `T^λ_ν` is
`k[y]/(y^n)` with `n = λ^i`: it has dimension `n` over `k`, and as a module over itself it is
an object of `V^λ_α`. -/
theorem exists_obj_regular_one (lam : Fin 1 → I → ℕ) (i : I) :
    Module.finrank k (TensorProductAlgebra Q lam ({i} : Multiset I)) = lam 0 i ∧
      ∃ X : FMod c d Q lam {i}, X.obj = regular (grading c d Q lam ({i} : Multiset I)) := by
  have h := Module.finrank_eq_card_basis (TensorProductAlgebra.dotBasis Q lam i)
  rw [Fintype.card_fin] at h
  exact ⟨h, ⟨regular _, isFiniteDimensional_regular_iff_finite.2
    (Module.Finite.of_basis (TensorProductAlgebra.dotBasis Q lam i))⟩, rfl⟩

/-- The free module of countably infinite rank over the block `T = T^λ_0` is not an object of
`V^λ_α`. -/
theorem not_exists_obj_freeCountable :
    ¬ ∃ X : FMod c d Q lam 0, X.obj = freeCountable c d Q lam := fun ⟨X, hX⟩ =>
  TensorProductAlgebra.not_isFiniteDimensional_freeCountable c d Q lam (hX ▸ X.property)

end Modules

/-! ### The complexes of `C↑` -/

section Complexes

/-- The differentials of a complex of objects of `V^λ_α` raise the homological degree by
one. -/
theorem d_eq_zero_of_ne (C : CochainComplex (FMod c d Q lam ν) ℤ) {i j : ℤ} (h : i + 1 ≠ j) :
    C.d i j = 0 :=
  C.shape i j h

/-- For an object `S` of `V^λ_α` that is concentrated in degree `0`, the complex
`⋯ → S{4} → S{2} → S → 0 → ⋯` with zero differentials, whose term of homological degree
`i ≤ 0` is `S{-2i}`, placed in degree `-2i`, lies in `C↑`, with `M = -1` and `N = 1`: its
terms vanish in the degrees `(i, j)` with `i ≥ 1` or `i + j ≤ -1`. -/
theorem upperComplexes_tower (S : FMod c d Q lam ν) (hS : ∀ j : ℤ, j ≠ 0 → S.obj.deg j = ⊥) :
    upperComplexes c d Q lam ν (CochainComplex.zeroDiff fun i : ℤ =>
      if i ≤ 0 then fdShift S (-2 * i) else fdZero k (grading c d Q lam ν)) := by
  refine ⟨-1, 1, fun i j h => ?_⟩
  show (if i ≤ 0 then fdShift S (-2 * i) else fdZero k (grading c d Q lam ν)).obj.deg j = ⊥
  by_cases hi : i ≤ 0
  · rw [if_pos hi]
    exact (fdShift_obj_deg_eq_bot_iff _ _ _).2 (hS _ (by omega))
  · rw [if_neg hi]
    rfl

/-- When `S` is not zero in degree `0`, infinitely many terms of that complex are not zero:
the term of homological degree `i ≤ 0` is not zero in degree `-2i`. -/
theorem tower_deg_ne_bot (S : FMod c d Q lam ν) (hS : S.obj.deg 0 ≠ ⊥) {i : ℤ} (hi : i ≤ 0) :
    ((CochainComplex.zeroDiff (C := FMod c d Q lam ν) fun i : ℤ =>
      if i ≤ 0 then fdShift S (-2 * i)
      else fdZero k (grading c d Q lam ν)).X i).obj.deg (-2 * i) ≠ ⊥ := by
  show (if i ≤ 0 then fdShift S (-2 * i)
    else fdZero k (grading c d Q lam ν)).obj.deg (-2 * i) ≠ ⊥
  rw [if_pos hi, Ne, fdShift_obj_deg_eq_bot_iff, sub_self]
  exact hS

/-- For an object `S` of `V^λ_α` that is not zero in degree `0`, the complex with zero
differentials and `S`, without shifts, in every homological degree `i ≤ 0` does not lie in
`C↑`: its terms do not vanish in the degrees `(i, 0)`, whatever `M` is. -/
theorem not_upperComplexes_flat (S : FMod c d Q lam ν) (hS : S.obj.deg 0 ≠ ⊥) :
    ¬ upperComplexes c d Q lam ν (CochainComplex.zeroDiff fun i : ℤ =>
      if i ≤ 0 then S else fdZero k (grading c d Q lam ν)) := by
  rintro ⟨M, N, h⟩
  have h1 : (if min M 0 ≤ 0 then S else fdZero k (grading c d Q lam ν)).obj.deg 0 = ⊥ :=
    h (min M 0) 0 (Or.inr (by rw [add_zero]; exact min_le_left M 0))
  rw [if_pos (min_le_right M 0)] at h1
  exact hS h1

/-- For an object `S` of `V^λ_α` that is not zero in degree `0`, the complex with zero
differentials and `S` in every homological degree does not lie in `C↑`: it is not zero in the
degrees `i ≥ N`, whatever `N` is. -/
theorem not_upperComplexes_const (S : FMod c d Q lam ν) (hS : S.obj.deg 0 ≠ ⊥) :
    ¬ upperComplexes c d Q lam ν (CochainComplex.zeroDiff fun _ : ℤ => S) := fun ⟨_, N, h⟩ =>
  hS (h N 0 (Or.inl le_rfl))

/-- For an object `S` of `V^λ_α` that is concentrated in degree `0`, the complex with `S` in
homological degree `n` and zero elsewhere lies in `C↑`. -/
theorem upperComplexes_stalk (S : FMod c d Q lam ν) (hS : ∀ j : ℤ, j ≠ 0 → S.obj.deg j = ⊥)
    (n : ℤ) :
    upperComplexes c d Q lam ν (CochainComplex.zeroDiff fun i : ℤ =>
      if i = n then S else fdZero k (grading c d Q lam ν)) := by
  refine ⟨n - 1, n + 1, fun i j h => ?_⟩
  show (if i = n then S else fdZero k (grading c d Q lam ν)).obj.deg j = ⊥
  by_cases hi : i = n
  · rw [if_pos hi]
    exact hS _ (by omega)
  · rw [if_neg hi]
    rfl

/-- The zero complex lies in `C↑`. -/
theorem upperComplexes_zero :
    upperComplexes c d Q lam ν
      (CochainComplex.zeroDiff fun _ : ℤ => fdZero k (grading c d Q lam ν)) :=
  ⟨0, 0, fun _ _ _ => rfl⟩

end Complexes

/-! ### The derived category -/

section Derived

/-- The objects of the derived category are the complexes of `C↑`. -/
theorem bijective_Q_obj : Function.Bijective (upperQuasiIso c d Q lam ν).Q.obj :=
  (Localization.Construction.objEquiv (upperQuasiIso c d Q lam ν)).bijective

/-- A morphism of complexes of `C↑` becomes an isomorphism in the derived category exactly
when it is a quasi-isomorphism: when it induces isomorphisms between the cohomology modules, in
every degree, of the underlying complexes of modules. -/
theorem isIso_Q_map_iff {C D : (upperComplexes c d Q lam ν).FullSubcategory} (f : C ⟶ D) :
    IsIso ((upperQuasiIso c d Q lam ν).Q.map f) ↔
      ∀ n : ℤ, IsIso (HomologicalComplex.homologyMap
        (((FMod.forget c d Q lam ν).mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom) n) := by
  refine ⟨fun hf n => (quasiIsoAt_iff_isIso_homologyMap _ n).1
    ((TensorProductAlgebra.quasiIso_of_isIso_Q_map c d Q lam ν f hf).quasiIsoAt n), fun hf => ?_⟩
  exact MorphismProperty.Q_inverts _ f ⟨fun n => (quasiIsoAt_iff_isIso_homologyMap _ n).2 (hf n)⟩

/-- The universal property of the derived category: a functor from the complexes of `C↑` that
sends the quasi-isomorphisms to isomorphisms factors through the derived category, in exactly
one way. -/
theorem existsUnique_lift {E : Type w} [Category.{w'} E]
    (G : (upperComplexes c d Q lam ν).FullSubcategory ⥤ E)
    (hG : ∀ {C D : (upperComplexes c d Q lam ν).FullSubcategory} (f : C ⟶ D),
      QuasiIso (((FMod.forget c d Q lam ν).mapHomologicalComplex (ComplexShape.up ℤ)).map
        f.hom) → IsIso (G.map f)) :
    ∃! G' : UpperDerivedCategory c d Q lam ν ⥤ E, (upperQuasiIso c d Q lam ν).Q ⋙ G' = G :=
  ⟨Localization.Construction.lift G fun _ _ f hf => hG f hf,
    Localization.Construction.fac G fun _ _ f hf => hG f hf,
    fun _ h => Localization.Construction.uniq _ _
      (h.trans (Localization.Construction.fac G fun _ _ f hf => hG f hf).symm)⟩

/-- Complexes of `C↑` that are isomorphic in the derived category have isomorphic cohomology
modules in every degree. -/
theorem nonempty_homology_iso_of_iso {C D : (upperComplexes c d Q lam ν).FullSubcategory}
    (e : (upperQuasiIso c d Q lam ν).Q.obj C ≅ (upperQuasiIso c d Q lam ν).Q.obj D) (n : ℤ) :
    Nonempty
      ((((FMod.forget c d Q lam ν).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          C.obj).homology n ≅
        (((FMod.forget c d Q lam ν).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          D.obj).homology n) :=
  TensorProductAlgebra.nonempty_homology_iso_of_iso c d Q lam ν e n

/-- A complex of `C↑` whose underlying complex of modules is exact in every degree is
isomorphic, in the derived category, to the zero complex. -/
theorem nonempty_iso_zero_of_exactAt (C Z : (upperComplexes c d Q lam ν).FullSubcategory)
    (hZ : Z.obj = CochainComplex.zeroDiff fun _ : ℤ => fdZero k (grading c d Q lam ν))
    (hC : ∀ n : ℤ, (((FMod.forget c d Q lam ν).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      C.obj).ExactAt n) :
    Nonempty ((upperQuasiIso c d Q lam ν).Q.obj C ≅ (upperQuasiIso c d Q lam ν).Q.obj Z) := by
  obtain ⟨Z, hZ'⟩ := Z
  subst hZ
  refine ⟨Localization.Construction.wIso (ObjectProperty.homMk 0) ⟨fun n => ?_⟩⟩
  exact (quasiIsoAt_iff_exactAt' _ n ((CochainComplex.exactAt_map_zeroDiff_iff _ _ n).2
    (TensorProductAlgebra.isZero_forget_fdZero c d Q lam ν))).2 (hC n)

/-- For an object `S₀` of `V^λ_α` that is not zero, a complex of `C↑` with `S₀` in homological
degree `n` and zero elsewhere is not isomorphic, in the derived category, to the zero
complex. -/
theorem isEmpty_iso_stalk_zero (S₀ : FMod c d Q lam ν) [Nontrivial S₀.obj] (n : ℤ)
    (S Z : (upperComplexes c d Q lam ν).FullSubcategory)
    (hS : S.obj = CochainComplex.zeroDiff fun i : ℤ =>
      if i = n then S₀ else fdZero k (grading c d Q lam ν))
    (hZ : Z.obj = CochainComplex.zeroDiff fun _ : ℤ => fdZero k (grading c d Q lam ν)) :
    IsEmpty ((upperQuasiIso c d Q lam ν).Q.obj S ≅ (upperQuasiIso c d Q lam ν).Q.obj Z) := by
  obtain ⟨S, hS'⟩ := S
  obtain ⟨Z, hZ'⟩ := Z
  subst hS hZ
  refine ⟨fun e => ?_⟩
  obtain ⟨e'⟩ := TensorProductAlgebra.nonempty_homology_iso_of_iso c d Q lam ν e n
  have h1 := (HomologicalComplex.exactAt_iff_isZero_homology _ n).1
    ((CochainComplex.exactAt_map_zeroDiff_iff (FMod.forget c d Q lam ν)
      (fun _ : ℤ => fdZero k (grading c d Q lam ν)) n).2
      (TensorProductAlgebra.isZero_forget_fdZero c d Q lam ν))
  have h2 := (CochainComplex.exactAt_map_zeroDiff_iff (FMod.forget c d Q lam ν) _ n).1
    ((HomologicalComplex.exactAt_iff_isZero_homology _ n).2 (h1.of_iso e'))
  rw [if_pos rfl] at h2
  have h3 : Subsingleton S₀.obj := ModuleCat.isZero_iff_subsingleton.1 h2
  exact not_nontrivial _ ‹Nontrivial S₀.obj›

end Derived

end General

/-! ### The example of the source: the trivial module of `k[y]/(y²)` -/

section Trivial

variable {I k : Type u} [Field k] (c : I → I → ℤ) (d : I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (KLRAlgebra.IsHomogeneous c Q)]
  [Fact (∀ i, c i i = 2 * d i)] (lam : Fin 1 → I → ℕ) (i : I)

/-- For one red strand with `λ^i = 2` and one black strand with label `i`, where the block is
`k[y]/(y²)`, the trivial module `k` is an object of `V^λ_α`, although it is not projective: it
has dimension `1`, it is concentrated in degree `0`, and the dot `y` acts on it by zero. -/
theorem exists_obj_trivial (hlam : lam 0 i = 2) :
    ∃ S : FMod c d Q lam {i}, S.obj = TensorProductAlgebra.trivialModule c d Q lam i hlam ∧
      Module.finrank k
          (RestrictScalars k (TensorProductAlgebra Q lam ({i} : Multiset I)) S.obj) = 1 ∧
        (∀ j : ℤ, S.obj.deg j = ⊥ ↔ j ≠ 0) ∧
          ∀ m : S.obj, TensorProductAlgebra.oneDot Q lam i • m = 0 :=
  ⟨TensorProductAlgebra.trivialOne c d Q lam i hlam, rfl,
    (TensorProductAlgebra.trivialModuleEquiv c d Q lam i hlam).finrank_eq.trans
      (Module.finrank_self k),
    fun _ => ⟨fun h hj =>
      TensorProductAlgebra.trivialOne_deg_zero_ne_bot c d Q lam i hlam (hj ▸ h),
      TensorProductAlgebra.trivialOne_deg_of_ne c d Q lam i hlam⟩,
    TensorProductAlgebra.oneDot_smul_trivialModule c d Q lam i hlam⟩

/-- The example of the source: over the block `k[y]/(y²)`, the complex
`⋯ → k{4} → k{2} → k → 0 → ⋯` with zero differentials, whose term of homological degree
`n ≤ 0` is the trivial module placed in degree `-2n`, lies in `C↑`, although none of its terms
of homological degree `n ≤ 0` is zero. -/
theorem upperComplexes_tower_trivial (hlam : lam 0 i = 2) :
    upperComplexes c d Q lam {i} (CochainComplex.zeroDiff fun n : ℤ =>
      if n ≤ 0 then fdShift (TensorProductAlgebra.trivialOne c d Q lam i hlam) (-2 * n)
      else fdZero k (grading c d Q lam ({i} : Multiset I))) ∧
      ∀ n : ℤ, n ≤ 0 →
        (fdShift (TensorProductAlgebra.trivialOne c d Q lam i hlam) (-2 * n)).obj.deg
          (-2 * n) ≠ ⊥ :=
  ⟨upperComplexes_tower c d Q lam {i} (TensorProductAlgebra.trivialOne c d Q lam i hlam)
    fun _ hj => TensorProductAlgebra.trivialOne_deg_of_ne c d Q lam i hlam hj, fun n _ => by
    rw [Ne, fdShift_obj_deg_eq_bot_iff, sub_self]
    exact TensorProductAlgebra.trivialOne_deg_zero_ne_bot c d Q lam i hlam⟩

/-- Over the block `k[y]/(y²)`, a complex of `C↑` with the trivial module in homological degree
`n` and zero elsewhere is not isomorphic, in the derived category, to the zero complex. -/
theorem isEmpty_iso_stalk_trivial_zero (hlam : lam 0 i = 2) (n : ℤ)
    (S Z : (upperComplexes c d Q lam {i}).FullSubcategory)
    (hS : S.obj = CochainComplex.zeroDiff fun m : ℤ =>
      if m = n then TensorProductAlgebra.trivialOne c d Q lam i hlam
      else fdZero k (grading c d Q lam ({i} : Multiset I)))
    (hZ : Z.obj = CochainComplex.zeroDiff fun _ : ℤ =>
      fdZero k (grading c d Q lam ({i} : Multiset I))) :
    IsEmpty ((upperQuasiIso c d Q lam {i}).Q.obj S ≅ (upperQuasiIso c d Q lam {i}).Q.obj Z) :=
  have := TensorProductAlgebra.nontrivial_trivialOne c d Q lam i hlam
  isEmpty_iso_stalk_zero c d Q lam {i} (TensorProductAlgebra.trivialOne c d Q lam i hlam) n S Z
    hS hZ

end Trivial

end KLR.UpperDerivedCategorySanity

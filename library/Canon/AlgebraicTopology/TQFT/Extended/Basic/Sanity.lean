import Canon.AlgebraicTopology.TQFT.Extended.Basic
import Canon.AlgebraicTopology.TQFT.CobordismHypothesis.Sanity
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.RingTheory.Polynomial.Basic
import Canon.Aliases.CategoryD

open CategoryTheory Limits MonoidalCategory ClosedOrientedManifold Set
open scoped Manifold

universe u

namespace ExtendedBasicSanity

/-- The identity of a Δ-generated space is a weak homotopy equivalence. -/
lemma weq_id (Z : DeltaGenerated.{u}) : DeltaGenerated.weakHomotopyEquivalences (𝟙 Z) := by
  refine ⟨?_, fun n x => ?_⟩
  · convert Function.bijective_id
    funext q
    obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective q
    rfl
  · refine ⟨fun a b h => ?_, fun b => ⟨b, ?_⟩⟩
    · induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      exact h
    · induction b using Quotient.inductionOn
      rfl

end ExtendedBasicSanity

section Frobenius

variable (K : Type*) [Field K]

/-- `K` with `tr = id` is a commutative Frobenius algebra. -/
theorem isCommFrobenius_id : (LinearMap.id : K →ₗ[K] K).IsCommFrobenius K :=
  ⟨inferInstance, fun x hx => by simpa using hx 1, fun y hy => by simpa using hy 1⟩

/-- Non-instance: the zero functional on `K` is not a Frobenius trace. -/
theorem not_isCommFrobenius_zero : ¬ (0 : K →ₗ[K] K).IsCommFrobenius K :=
  fun h => one_ne_zero (h.nondegenerate.1 1 fun y => by simp)

/-- Non-instance: the Laurent polynomials are not a commutative Frobenius algebra for any trace
(they are infinite-dimensional, although the residue `coeff 0` is a non-degenerate trace). -/
theorem not_isCommFrobenius_laurent (tr : LaurentPolynomial K →ₗ[K] K) :
    ¬ tr.IsCommFrobenius K := fun h => by
  have := h.finite
  exact Polynomial.not_finite (R := K) (FiniteDimensional.of_injective
    (Polynomial.toLaurentAlg (R := K)).toLinearMap (by
      rw [AlgHom.coe_toLinearMap, Polynomial.coe_toLaurentAlg]
      exact Polynomial.toLaurent_injective))

/-- Agreement: for a commutative algebra, a commutative Frobenius trace is exactly an ambialgebra
trace (`LinearMap.IsAmbialgebra`, whose symmetry `tr (a b) = tr (b a)` is then automatic). -/
theorem isCommFrobenius_iff_isAmbialgebra {A : Type*} [CommRing A] [Algebra K A]
    (tr : A →ₗ[K] K) : tr.IsCommFrobenius K ↔ tr.IsAmbialgebra K :=
  ⟨fun h => ⟨h.1, h.2, fun a b => by rw [mul_comm]⟩, fun h => ⟨h.1, h.2⟩⟩

/-- Non-instance: on the two-dimensional algebra `K × K` the first projection is a nonzero
functional whose pairing is degenerate, `(0, 1)` being orthogonal to everything, so it is no
Frobenius trace. -/
theorem not_isCommFrobenius_fst :
    LinearMap.fst K K K ≠ 0 ∧ ¬ (LinearMap.fst K K K).IsCommFrobenius K := by
  refine ⟨fun h => by simpa using LinearMap.congr_fun h (1, 0), fun h => ?_⟩
  simpa using congrArg Prod.snd (h.nondegenerate.1 (0, 1) fun y => by simp)

/-- A functional on a nonzero commutative Frobenius algebra is not zero. -/
theorem isCommFrobenius_ne_zero {A : Type*} [CommRing A] [Algebra K A] [Nontrivial A]
    {tr : A →ₗ[K] K} (h : tr.IsCommFrobenius K) : tr ≠ 0 := by
  rintro rfl
  exact one_ne_zero (h.nondegenerate.1 1 fun y => by simp)

/-- A commutative Frobenius trace vanishes on no nonzero ideal: the only ideal in its kernel is
zero. -/
theorem isCommFrobenius_ideal_eq_bot {A : Type*} [CommRing A] [Algebra K A] {tr : A →ₗ[K] K}
    (h : tr.IsCommFrobenius K) (I : Ideal A) (hI : ∀ a ∈ I, tr a = 0) : I = ⊥ :=
  (Submodule.eq_bot_iff I).2 fun x hx => h.nondegenerate.1 x fun y =>
    hI (x * y) (I.mul_mem_right y hx)

/-- Model with a nilpotent: on the dual numbers `K[ε]` the coefficient of `ε` is a Frobenius
trace, as for the cohomology of the two-sphere. -/
theorem isCommFrobenius_dualNumber_snd :
    (TrivSqZeroExt.sndHom K K).IsCommFrobenius K := by
  have : Module.Finite K (TrivSqZeroExt K K) :=
    inferInstanceAs (Module.Finite K (K × K))
  have key : ∀ x : TrivSqZeroExt K K,
      (∀ y, TrivSqZeroExt.sndHom K K (x * y) = 0) → x = 0 := fun x hx => by
    have h1 := hx 1
    have h2 := hx (TrivSqZeroExt.inr 1)
    simp at h1 h2
    exact TrivSqZeroExt.ext (by simpa using h2) h1
  exact ⟨this, ⟨key, fun y hy => key y fun x => by rw [mul_comm]; exact hy x⟩⟩

/-- Non-instance: the constant coefficient on `K[ε]` is a nonzero functional that kills the ideal
of `ε`, so it is no Frobenius trace. -/
theorem not_isCommFrobenius_dualNumber_fst :
    ¬ ((TrivSqZeroExt.fstHom K K K).toLinearMap).IsCommFrobenius K := fun h => by
  have h1 := h.nondegenerate.1 (TrivSqZeroExt.inr 1) fun y => by simp
  simpa using congrArg TrivSqZeroExt.snd h1

end Frobenius

section Linear

variable (k : Type u) [Field k]

/-- Test (rung 1, `qt-def-k-linear-category`): `Vect(k)` is a `k`-linear category. -/
theorem moduleCat_linear : Nonempty (CategoryTheory.Linear k (ModuleCat.{u} k)) :=
  ⟨inferInstance⟩

/-- Test (rung 1, `qt-def-k-linear-category`): the identity functor of a `k`-linear category is
`k`-linear. -/
theorem functor_id_linear (C : Type (u + 1)) [Category.{u} C] [Preadditive C]
    [CategoryTheory.Linear k C] : (𝟭 C).Linear k :=
  inferInstance

/-- Agreement: `V ⊗ -` is cocontinuous and `k`-linear (a left adjoint, `k`-linear in `f`). -/
theorem tensorLeft_isCocontinuousLinear (V : ModuleCat.{u} k) :
    (tensorLeft V).IsCocontinuousLinear k where
  linear := inferInstance
  preservesColimits := (ihom.adjunction V).leftAdjoint_preservesColimits

/-- `V ⊗ -` is a 1-morphism `Vect(k) → Vect(k)` of `Vect₂(k)`. -/
theorem exists_vect2_hom_tensorLeft (V : ModuleCat.{u} k) :
    ∃ F : (⟨ModuleCat.{u} k⟩ : Vect2 k) ⟶ ⟨ModuleCat.{u} k⟩, F.toFunctor = tensorLeft V :=
  ⟨⟨tensorLeft V, tensorLeft_isCocontinuousLinear k V⟩, rfl⟩

/-- Non-instance: the functor constant at `k` is not a 1-morphism of `Vect₂(k)` (not additive). -/
theorem not_isCocontinuousLinear_const :
    ¬ ((Functor.const (ModuleCat.{u} k)).obj (ModuleCat.of k k)).IsCocontinuousLinear k := by
  intro h
  have := h.additive
  have h0 := Functor.map_zero ((Functor.const (ModuleCat.{u} k)).obj (ModuleCat.of k k))
    (ModuleCat.of k k) (ModuleCat.of k k)
  have h1 := congrArg (fun f => f.hom (1 : k)) h0
  simp at h1

/-- Strictness: the associator of `Vect₂(k)` is the identity 2-cell. -/
theorem Vect2.associator_eq_refl {W X Y Z : Vect2.{u, u} k} (F : W ⟶ X) (G : X ⟶ Y)
    (H : Y ⟶ Z) : Bicategory.associator F G H = Iso.refl _ :=
  rfl

/-- The 1-category law `𝟙 ≫ F = F` holds on the nose in `Vect₂(k)`. -/
theorem Vect2.id_comp_eq {X Y : Vect2.{u, u} k} (F : X ⟶ Y) : 𝟙 X ≫ F = F :=
  rfl

/-- 2-cells: a linear map `f : V → W` gives the 2-cell `V ⊗ - ⇒ W ⊗ -` with components `f ▷ X`. -/
theorem Vect2.exists_twoCell_tensorLeft {V W : ModuleCat.{u} k} (f : V ⟶ W) :
    ∃ α : (⟨tensorLeft V, tensorLeft_isCocontinuousLinear k V⟩ :
        (⟨ModuleCat.{u} k⟩ : Vect2 k) ⟶ ⟨ModuleCat.{u} k⟩) ⟶
      ⟨tensorLeft W, tensorLeft_isCocontinuousLinear k W⟩,
      ∀ X, NatTrans.app (F := tensorLeft V) (G := tensorLeft W) α X = f ▷ X :=
  ⟨(tensoringLeft _).map f, fun _ => rfl⟩

/-- Agreement: the tensor product `(V, W) ↦ V ⊗ W` of `Vect(k)` is `k`-bilinear. -/
theorem isBilinear_tensor : Functor.IsBilinear k (tensor (ModuleCat.{u} k)) := by
  refine ⟨fun V => @Functor.IsCocontinuousLinear.mk _ _ _ _ _ _ _ _ _ _ _
      (by constructor; simp) (by constructor; simp) ?_,
    fun W => @Functor.IsCocontinuousLinear.mk _ _ _ _ _ _ _ _ _ _ _
      (by constructor; simp) (by constructor; simp) ?_⟩
  · have := (ihom.adjunction V).leftAdjoint_preservesColimits
    exact preservesColimits_of_natIso
      (NatIso.ofComponents (fun _ => Iso.refl _) (by simp) :
        tensorLeft V ≅ (Functor.curry.obj (tensor (ModuleCat.{u} k))).obj V)
  · have := (ihom.adjunction W).leftAdjoint_preservesColimits
    exact preservesColimits_of_natIso
      (NatIso.ofComponents (fun X => β_ W X) (by simp) :
        tensorLeft W ≅ (Functor.curry.obj (tensor (ModuleCat.{u} k))).flip.obj W)

/-- Non-instance: the projection `(V, W) ↦ W` is not bilinear (`V ↦ W` is constant). -/
theorem not_isBilinear_snd :
    ¬ Functor.IsBilinear k (CategoryTheory.Prod.snd (ModuleCat.{u} k) (ModuleCat.{u} k)) := by
  intro h
  have := (h.2 (ModuleCat.of k k)).additive
  have h0 := Functor.map_zero
    ((Functor.curry.obj (CategoryTheory.Prod.snd _ _)).flip.obj (ModuleCat.of k k))
    (ModuleCat.of k k) (ModuleCat.of k k)
  have h1 := congrArg (fun f => f.hom (1 : k)) h0
  simp at h1

/-- Non-instance: the projection `(V, W) ↦ V` is not bilinear (`W ↦ V` is constant). -/
theorem not_isBilinear_fst :
    ¬ Functor.IsBilinear k (CategoryTheory.Prod.fst (ModuleCat.{u} k) (ModuleCat.{u} k)) := by
  intro h
  have := (h.1 (ModuleCat.of k k)).additive
  have h0 := Functor.map_zero
    ((Functor.curry.obj (CategoryTheory.Prod.fst _ _)).obj (ModuleCat.of k k))
    (ModuleCat.of k k) (ModuleCat.of k k)
  have h1 := congrArg (fun f => f.hom (1 : k)) h0
  simp at h1

/-- Non-instance: the projection `(V, W) ↦ V` does not exhibit `Vect(k)` as `Vect(k) ⊠ Vect(k)`. -/
theorem not_isTensorProduct_fst :
    ¬ Functor.IsTensorProduct k (CategoryTheory.Prod.fst (ModuleCat.{u} k) (ModuleCat.{u} k)) :=
  fun h => not_isBilinear_fst k h.1

/-- Non-instance (universal property): the zero functor `(V, W) ↦ 0` does not exhibit `Vect(k)` as
`Vect(k) ⊠ Vect(k)`: factoring `⊗` through it as `P ⋙ G'` with `G'` additive would make
`k ≅ k ⊗ k ≅ G' 0` zero. -/
theorem not_isTensorProduct_zero :
    ¬ Functor.IsTensorProduct k
      ((Functor.const (ModuleCat.{u} k × ModuleCat.{u} k)).obj (ModuleCat.of k PUnit.{u + 1})) := by
  rintro ⟨-, hfac, -⟩
  obtain ⟨G', hG', ⟨e⟩⟩ := hfac (ModuleCat.{u} k) (tensor (ModuleCat.{u} k)) (isBilinear_tensor k)
  have := hG'.additive
  have h0 : IsZero (G'.obj (ModuleCat.of k PUnit.{u + 1})) :=
    G'.map_isZero (ModuleCat.isZero_of_subsingleton _)
  have h1 : IsZero (ModuleCat.of k k ⊗ ModuleCat.of k k) :=
    h0.of_iso (e.app (ModuleCat.of k k, ModuleCat.of k k)).symm
  have h2 : IsZero (ModuleCat.of k k) := h1.of_iso (λ_ (ModuleCat.of k k)).symm
  exact one_ne_zero ((ModuleCat.subsingleton_of_isZero h2).elim (1 : k) 0)

end Linear

section Coevaluation

variable {n : ℕ}

/-- `M̄` has the opposite orientation at every point (never the same one). -/
theorem ClosedOrientedManifold.neg_orientation_ne (M : ClosedOrientedManifold.{u} n) (x : M) :
    M.neg.orientation.toFun x ≠ M.orientation.toFun x :=
  fun h => Module.Ray.ne_neg_self (M.orientation.toFun x) h.symm

/-- Degenerate case `M = ∅`: every cobordism witnessing a coevaluation of an empty manifold has
empty total space (it is the cylinder `M̄ × [0, 1]`). -/
theorem isEmpty_of_isCoevaluation {C : OrientedBordismCategory.{u} n}
    (S : DisjointUnionMonoidal C) (M : ClosedOrientedManifold.{u} n) [IsEmpty M]
    (f : CobordismClass (𝟙_ S.Cob) (S.monoidal.tensorObj M.neg M)) (hf : S.IsCoevaluation M f) :
    ∃ W : Cobordism (S.monoidal.tensorObj M.neg M) (𝟙_ S.Cob), f.dual = W.toClass ∧
      IsEmpty W.W := by
  obtain ⟨W, hW, F, -⟩ := hf
  exact ⟨W, hW, ⟨fun x => IsEmpty.false (α := M) (F.symm x).1⟩⟩

end Coevaluation

namespace ExtendedBasicSanity

/-- The trace `a ↦ a 0 + a 1` of the split commutative algebra `ℚ^{Fin 2} = ℚ × ℚ`. -/
def sumTrace : (Fin 2 → ℚ) →ₗ[ℚ] ℚ where
  toFun a := ∑ i, a i
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' c a := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

@[simp]
theorem sumTrace_apply (a : Fin 2 → ℚ) : sumTrace a = ∑ i, a i := rfl

/-- `tr (x · e_i) = x i` for the basis vector `e_i = Pi.single i 1`. -/
theorem sumTrace_mul_single (x : Fin 2 → ℚ) (i : Fin 2) : sumTrace (x * Pi.single i 1) = x i := by
  rw [sumTrace_apply, Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
    (fun h => (h (Finset.mem_univ i)).elim)]
  simp

/-- `tr (e_i · y) = y i` for the basis vector `e_i = Pi.single i 1`. -/
theorem sumTrace_single_mul (y : Fin 2 → ℚ) (i : Fin 2) : sumTrace (Pi.single i 1 * y) = y i := by
  rw [mul_comm, sumTrace_mul_single]

/-- Model: the split algebra `ℚ × ℚ = ℚ^{Fin 2}` with the trace `a ↦ a 0 + a 1` is a commutative
Frobenius algebra over `ℚ`: it is 2-dimensional and the pairing `tr (a b) = a 0 b 0 + a 1 b 1` is
the dot product, which is nondegenerate (Lurie, Definition 1.1.12; Juhász, §4, p. 30). -/
theorem isCommFrobenius_sumTrace : sumTrace.IsCommFrobenius ℚ where
  finite := inferInstance
  nondegenerate :=
    ⟨fun x hx => funext fun i => by
        have h := hx (Pi.single i 1)
        rw [LinearMap.compr₂_apply, LinearMap.mul_apply', sumTrace_mul_single] at h
        exact h,
      fun y hy => funext fun i => by
        have h := hy (Pi.single i 1)
        rw [LinearMap.compr₂_apply, LinearMap.mul_apply', sumTrace_single_mul] at h
        exact h⟩

/-- The split algebra is not a field (`e_0 e_1 = 0`): the model is a genuine 2-dimensional Frobenius
algebra, not the ground field with its identity trace. -/
theorem sumTrace_zero_divisor :
    (![1, 0] : Fin 2 → ℚ) * ![0, 1] = 0 ∧ (![1, 0] : Fin 2 → ℚ) ≠ 0 := by
  refine ⟨funext fun j => ?_, fun h => ?_⟩
  · fin_cases j <;> simp
  · have := congrFun h 0
    simp at this

/-- Model: `Vect(ℚ)`, the cocomplete `ℚ`-linear category of `ℚ`-vector spaces, as an object of
`Vect₂(ℚ)` (Lurie, Example 1.2.4). -/
noncomputable abbrev vectRat : Vect2.{0, 0} ℚ := ⟨ModuleCat.{0} ℚ⟩

/-- The plane `ℚ²` as an object of `Vect(ℚ)`. -/
abbrev planeRat : ModuleCat.{0} ℚ := ModuleCat.of ℚ (Fin 2 → ℚ)

/-- Model: `ℚ² ⊗ -` is a cocontinuous `ℚ`-linear functor `Vect(ℚ) → Vect(ℚ)` (Lurie, Example
1.2.4: a 1-morphism of `Vect₂(ℚ)`). -/
theorem isCocontinuousLinear_tensorLeftPlane :
    (tensorLeft planeRat).IsCocontinuousLinear ℚ :=
  tensorLeft_isCocontinuousLinear ℚ planeRat

/-- Model: `ℚ² ⊗ -` as a 1-morphism `Vect(ℚ) → Vect(ℚ)` of `Vect₂(ℚ)` (Lurie, Example 1.2.4). -/
noncomputable def tensorLeftPlaneHom : Vect2.Hom vectRat vectRat :=
  ⟨(tensorLeft planeRat : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℚ), isCocontinuousLinear_tensorLeftPlane⟩

/-- The 1-morphism `ℚ² ⊗ -` is not the identity: it doubles the dimension of `ℚ`. -/
theorem finrank_tensorLeftPlaneHom_obj :
    Module.finrank ℚ
      ((tensorLeftPlaneHom.obj (ModuleCat.of ℚ ℚ) : ModuleCat.{0} ℚ) : Type) = 2 := by
  show Module.finrank ℚ (TensorProduct ℚ (Fin 2 → ℚ) ℚ) = 2
  simp [Module.finrank_tensorProduct]

end ExtendedBasicSanity

namespace AliasAgreement.CategoryD
open CategoryTheory CategoryTheory.Limits MonoidalCategory
universe w₁ w₂ v₁ v₂ u₁ u₂ v

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: qt-def-k-linear-category. -/
theorem nonempty_linear_iff_bilinear (k : Type w₁) [Field k] (C : Type u) [Category.{v} C] :
    (∃ P : Preadditive C, letI := P; Nonempty (Linear k C)) ↔
      ∃ A : ∀ X Y : C, AddCommGroup (X ⟶ Y), letI := A;
        ∃ M : ∀ X Y : C, Module k (X ⟶ Y), letI := M;
          ∀ X Y Z : C, ∃ b : (X ⟶ Y) →ₗ[k] (Y ⟶ Z) →ₗ[k] (X ⟶ Z),
            ∀ (f : X ⟶ Y) (g : Y ⟶ Z), b f g = f ≫ g := by
  first
  | exact Aliases.CategoryD.nonempty_linear_iff_bilinear
      (k := k)
      (C := C)
  | exact Aliases.CategoryD.nonempty_linear_iff_bilinear
      (k := k)
      (C := C) ..
  | (apply Aliases.CategoryD.nonempty_linear_iff_bilinear <;> assumption)

end AliasAgreement.CategoryD

namespace ExtendedBasicRows

/-- Duality of cobordism classes is an involution, `[W]** = [W]`: the identity of the total
space carries the twice-reversed orientation to the original one and fixes both ends.
Duplicate of `CobordismClass.dual_dual`. -/
theorem dual_dual_class {n : ℕ} {Y₀ Y₁ : ClosedOrientedManifold.{u} n}
    (f : CobordismClass Y₀ Y₁) : f.dual.dual = f := by
  refine Quot.ind (β := fun f : CobordismClass Y₀ Y₁ => f.dual.dual = f) (fun W => ?_) f
  refine Quot.sound ⟨Diffeomorph.refl _ _ _, fun x b b' hb => ?_, ?_, ?_⟩
  · have := Module.Finite.of_basis b
    have hbb : ∀ i, b' i = b i := fun i => by
      rw [hb i]
      erw [Diffeomorph.coe_refl, mfderiv_id]
      rfl
    have hbo : b'.orientation = b.orientation :=
      congrArg Module.Basis.orientation (Module.Basis.eq_of_apply_eq hbb)
    have hc : -(-W.orientation.toFun x) = W.orientation.toFun x :=
      (Orientation.eq_or_eq_neg _ _ (Module.finrank_eq_card_basis b).symm).resolve_right
        fun h => Module.Ray.ne_neg_self _ h.symm
    exact (Iff.of_eq (congrArg (b.orientation = ·) hc)).trans
      (Iff.of_eq (congrArg (· = W.orientation.toFun x) hbo.symm))
  · exact funext fun _ => rfl
  · exact funext fun _ => rfl

end ExtendedBasicRows

namespace ExtendedBasicRows

variable (k : Type u) [Field k]

/-- The identities and composition of the 1-category of `Vect₂(k)` are those underlying the
strict 2-category `Vect2.bicategory`, on the nose: the two instances cannot diverge.
Catalogue: qt-con-the-strict-2-category-vect2-k-of-cocomplete-k-linear-categor. -/
theorem vect2_categoryStruct_eq_bicategory :
    (inferInstance : Category (Vect2.{u, u} k)).toCategoryStruct =
      (Vect2.bicategory : Bicategory (Vect2.{u, u} k)).toCategoryStruct :=
  rfl

/-- The 1-category of `Vect₂(k)` is, on the nose, Mathlib's category of the strict bicategory
`Vect₂(k)` (identities, composition and laws alike).
Catalogue: qt-con-the-strict-2-category-vect2-k-of-cocomplete-k-linear-categor. -/
theorem vect2_category_eq_strictBicategory :
    (inferInstance : Category (Vect2.{u, u} k)) = StrictBicategory.category (Vect2.{u, u} k) :=
  rfl

open scoped ContDiff in
/-- Dictionary: `f : ∅ ⟶ M̄ ⊔ M` is a coevaluation exactly when `f` itself is the dual class
`[W]*` of a cobordism `W : M̄ ⊔ M → ∅` carried by the cylinder `M̄ × [0, 1]` with the inclusions
of `M̄` and `M` on its two ends.
Catalogue: qt-def-coevaluation-map-duality. -/
theorem isCoevaluation_iff_eq_dual {n : ℕ} {C : OrientedBordismCategory.{u} n}
    (S : DisjointUnionMonoidal C) (M : ClosedOrientedManifold.{u} n)
    (f : CobordismClass (𝟙_ S.Cob) (S.monoidal.tensorObj M.neg M)) :
    S.IsCoevaluation M f ↔
      ∃ W : Cobordism (S.monoidal.tensorObj M.neg M) S.monoidal.tensorUnit,
        f = W.toClass.dual ∧
        ∃ F : Diffeomorph (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1))
            (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)) (M.neg × unitInterval) W.W ∞,
          ∀ y : M, F (y, 0) = W.inclIn (S.inl M.neg M y) ∧
            F (y, 1) = W.inclIn (S.inr M.neg M y) := by
  constructor
  · rintro ⟨W, hW, hF⟩
    exact ⟨W, (dual_dual_class f).symm.trans (congrArg CobordismClass.dual hW), hF⟩
  · rintro ⟨W, hW, hF⟩
    exact ⟨W, (congrArg CobordismClass.dual hW).trans (dual_dual_class W.toClass), hF⟩

/-- The preadditive category of abelian groups is `ℤ`-linear (as every preadditive category is) but
not `ℚ`-linear: a `ℚ`-linear structure would give an endomorphism `h = (1/2) • 𝟙` of `ℤ` with
`h + h = 𝟙`, so an integer `m = h 1` with `m + m = 1`. A reading of `ℚ`-linear as preadditive
alone, or one that forgets which scalars act, admits this category.
Catalogue: qt-def-k-linear-category. -/
theorem not_nonempty_linear_rat_addCommGrpCat :
    Nonempty (Linear ℤ AddCommGrpCat.{0}) ∧ ¬ Nonempty (Linear ℚ AddCommGrpCat.{0}) := by
  refine ⟨⟨inferInstance⟩, ?_⟩
  rintro ⟨L⟩
  obtain ⟨h, hh⟩ : ∃ h : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ, h + h = 𝟙 _ :=
    ⟨(1 / 2 : ℚ) • 𝟙 _, by rw [← two_smul ℚ, smul_smul]; norm_num⟩
  have h1 : h.hom 1 + h.hom 1 = (1 : ℤ) := by
    simpa using congrArg (fun g => g.hom (1 : ℤ)) hh
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m + m = 1 := ⟨h.hom 1, h1⟩
  omega

/-- In a `k`-linear category the scalars act centrally: `(c • 𝟙 X) ≫ f = f ≫ (c • 𝟙 Y)`, both
sides being `c • f`; this uses that composition is `k`-linear in each variable.
Catalogue: qt-def-k-linear-category. -/
theorem linear_smul_id_comp_eq_comp_smul_id {C : Type*} [Category C] [Preadditive C]
    [Linear k C] {X Y : C} (c : k) (f : X ⟶ Y) : (c • 𝟙 X) ≫ f = f ≫ (c • 𝟙 Y) := by
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

end ExtendedBasicRows

import Canon.AlgebraicGeometry.Variety.Isotrivial
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.FieldTheory.RatFunc.IntermediateField

universe u

open CategoryTheory Limits

/-- Degenerate case (transcendence degree `0`): every field `k` is a function field with field of
constants `k`, the function field of `V = Spec k`. -/
theorem Algebra.isFunctionFieldWithConstants_self (k : Type*) [Field k] :
    Algebra.IsFunctionFieldWithConstants k k where
  toEssFiniteType := inferInstance
  algebraicClosure_eq_bot := eq_bot_iff.2 fun x _ => IntermediateField.mem_bot.2 ⟨x, rfl⟩

/-- Non-instance: `ℂ` is not a function field with field of constants `ℝ`. The extension is
finitely generated, but `i` is algebraic over `ℝ` and not real, so `ℝ` is not algebraically
closed in `ℂ`. -/
theorem Algebra.not_isFunctionFieldWithConstants_real_complex :
    ¬ Algebra.IsFunctionFieldWithConstants ℝ ℂ := by
  intro h
  have hI : Complex.I ∈ algebraicClosure ℝ ℂ :=
    mem_algebraicClosure_iff.2 (Algebra.IsAlgebraic.isAlgebraic Complex.I)
  rw [h.algebraicClosure_eq_bot, IntermediateField.mem_bot] at hI
  obtain ⟨r, hr⟩ := hI
  have him := congrArg Complex.im hr
  simp only [Complex.coe_algebraMap, Complex.ofReal_im, Complex.I_im, zero_ne_one] at him

/-- The rational function field `k(t)`, the function field of the affine line `𝔸¹_k`, is a
function field with field of constants `k` (transcendence degree `1`): it is the fraction field of
the finitely generated `k`-algebra `k[t]`, and every non-constant rational function is
transcendental over `k`. -/
theorem Algebra.isFunctionFieldWithConstants_ratFunc (k : Type*) [Field k] :
    Algebra.IsFunctionFieldWithConstants k (RatFunc k) where
  toEssFiniteType := by
    have : Algebra.EssFiniteType (Polynomial k) (RatFunc k) :=
      Algebra.EssFiniteType.of_isLocalization (RatFunc k) (nonZeroDivisors (Polynomial k))
    exact Algebra.EssFiniteType.comp k (Polynomial k) (RatFunc k)
  algebraicClosure_eq_bot := by
    refine eq_bot_iff.2 fun f hf => ?_
    rw [mem_algebraicClosure_iff] at hf
    by_contra hne
    refine RatFunc.transcendental_of_ne_C f ?_ hf
    rintro ⟨c, rfl⟩
    exact hne (IntermediateField.mem_bot.2 ⟨c, by rw [RatFunc.algebraMap_eq_C]⟩)

/-- Standard example: the rational function field `ℚ(t) = ℚ(𝔸¹_ℚ)` is a function field with
field of constants `ℚ` (Poonen, Rational points on varieties, §9.5, Definition 9.5.6, with
`k = ℚ` and `V = 𝔸¹_ℚ`). -/
theorem Algebra.isFunctionField_ratFuncRat :
    Algebra.IsFunctionFieldWithConstants ℚ (RatFunc ℚ) := by
  convert Algebra.isFunctionFieldWithConstants_ratFunc ℚ
  exact Subsingleton.elim _ _

namespace AlgebraicGeometry

variable {K : Type u} [Field K] {X : Scheme.{u}}

set_option backward.isDefEq.respectTransparency.types false in
/-- Being a variety is invariant under precomposition with an isomorphism. -/
theorem isVariety_iso_comp {k : Type u} [Field k] {Y Z : Scheme.{u}} (e : Y ⟶ Z)
    [IsIso e] (g : Z ⟶ Spec (.of k)) [IsVariety g] : IsVariety (e ≫ g) := by
  have : LocallyOfFiniteType (e ≫ g) :=
    (MorphismProperty.cancel_left_of_respectsIso @LocallyOfFiniteType e g).2 inferInstance
  have : QuasiCompact (e ≫ g) :=
    (MorphismProperty.cancel_left_of_respectsIso @QuasiCompact e g).2 inferInstance
  have : IsSeparated (e ≫ g) :=
    (MorphismProperty.cancel_left_of_respectsIso @IsSeparated e g).2 inferInstance
  exact {}

set_option backward.isDefEq.respectTransparency.types false in
/-- The base change `Y ×_k K` of a `k`-variety `Y` along `Spec K ⟶ Spec k` is a
`K`-variety. -/
theorem isVariety_pullback_snd {k : Type u} [Field k] {Y : Scheme.{u}}
    (f₀ : Y ⟶ Spec (.of k)) [IsVariety f₀] (g : Spec (.of K) ⟶ Spec (.of k)) :
    IsVariety (pullback.snd f₀ g) := by
  have : LocallyOfFiniteType (pullback.snd f₀ g) :=
    MorphismProperty.pullback_snd (P := @LocallyOfFiniteType) _ _ inferInstance
  have : QuasiCompact (pullback.snd f₀ g) :=
    MorphismProperty.pullback_snd (P := @QuasiCompact) _ _ inferInstance
  have : IsSeparated (pullback.snd f₀ g) :=
    MorphismProperty.pullback_snd (P := @IsSeparated) _ _ inferInstance
  exact {}

/-- Test (Poonen, Example 9.5.3): for a `k`-variety `Y`, its base change `Y_K = Y ×_k K` is a
constant `K`-scheme. -/
theorem isConstantVariety_baseChange (k : Type u) [Field k] [Algebra k K] {Y : Scheme.{u}}
    (f₀ : Y ⟶ Spec (.of k)) [IsVariety f₀] :
    IsConstantVariety k (pullback.snd f₀ (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :=
  ⟨⟨Y, f₀, Iso.refl _⟩, inferInstance⟩

/-- A constant `K`-scheme is a `K`-variety: the model over `k` is a `k`-variety and varieties are
stable under base change. -/
theorem IsConstantVariety.isVariety {k : Type u} [Field k] [Algebra k K]
    {f : X ⟶ Spec (.of K)} (h : IsConstantVariety k f) : IsVariety f := by
  obtain ⟨m, hm⟩ := h
  let e := (Over.forget _).mapIso m.iso
  have hw : e.inv ≫ pullback.snd m.f₀ (Spec.map (CommRingCat.ofHom (algebraMap k K))) = f :=
    Over.w m.iso.inv
  have hv := isVariety_pullback_snd m.f₀ (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  have hi : IsIso e.inv := ⟨⟨e.hom, e.inv_hom_id, e.hom_inv_id⟩⟩
  rw [← hw]
  exact @isVariety_iso_comp K _ _ _ e.inv hi _ hv

/-- Degenerate case `k = K` (a field is a function field over itself): a `K`-scheme is constant
over `K` exactly when it is a `K`-variety. -/
theorem isConstantVariety_self_iff (f : X ⟶ Spec (.of K)) :
    IsConstantVariety K f ↔ IsVariety f := by
  refine ⟨IsConstantVariety.isVariety, fun hf => ⟨⟨X, f, ?_⟩, hf⟩⟩
  have hg : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 _ := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap K K))) := by
    rw [hg]
    infer_instance
  refine Over.isoMk (asIso (pullback.fst f _)) ?_
  have hc := pullback.condition (f := f) (g := Spec.map (CommRingCat.ofHom (algebraMap K K)))
  simp only [Over.mk_hom, asIso_hom]
  rw [hc]
  conv_lhs => arg 2; rw [hg]
  exact Category.comp_id _

/-- Constancy is stable under finite extension of the base: if `X` is constant over `k` then
`X_{K'}` is constant over the field of constants of `K'`. -/
theorem IsConstantVariety.baseChange {k : Type u} [Field k] [Algebra k K] {f : X ⟶ Spec (.of K)}
    (h : IsConstantVariety k f) (L : IntermediateField K (AlgebraicClosure K)) :
    IsConstantVariety (algebraicClosure k L)
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap K L)))) := by
  obtain ⟨m, hm⟩ := h
  have hsq : Spec.map (CommRingCat.ofHom (algebraMap (algebraicClosure k L) L)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (algebraicClosure k L))) =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  have key : ∀ g₁ g₂ : Spec (.of L) ⟶ Spec (.of k), g₁ = g₂ →
      ((Over.pullback g₁).obj (Over.mk m.f₀) ≅ (Over.pullback g₂).obj (Over.mk m.f₀)) := by
    rintro g₁ _ rfl
    exact Iso.refl _
  refine ⟨⟨pullback m.f₀ (Spec.map (CommRingCat.ofHom (algebraMap k (algebraicClosure k L)))),
    pullback.snd _ _, ?_⟩, isVariety_pullback_snd _ _⟩
  exact ((Over.pullbackComp _ _).app (Over.mk m.f₀)).symm ≪≫ key _ _ hsq ≪≫
    (Over.pullbackComp _ _).app (Over.mk m.f₀) ≪≫
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).mapIso m.iso

/-- Constant varieties are isotrivial (take `K' = K`). -/
theorem IsConstantVariety.isIsotrivialVariety {k : Type u} [Field k] [Algebra k K]
    {f : X ⟶ Spec (.of K)} (h : IsConstantVariety k f) : IsIsotrivialVariety k f :=
  ⟨⊥, FiniteDimensional.of_finrank_pos (by rw [IntermediateField.finrank_bot]; exact one_pos),
    h.baseChange ⊥⟩

/-- An isotrivial `K`-scheme becomes a variety after a finite extension `K' / K`: the witness
`X_{K'}` of isotriviality is a `K'`-variety. -/
theorem IsIsotrivialVariety.exists_isVariety {k : Type u} [Field k] [Algebra k K]
    {f : X ⟶ Spec (.of K)} (h : IsIsotrivialVariety k f) :
    ∃ K' : IntermediateField K (AlgebraicClosure K), FiniteDimensional K K' ∧
      IsVariety (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap K K')))) := by
  obtain ⟨K', hK', hc⟩ := h
  exact ⟨K', hK', hc.isVariety⟩

end AlgebraicGeometry

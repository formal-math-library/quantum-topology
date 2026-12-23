/-
Restriction along an equivalence over pointed finite sets is an equivalence.
-/
import Canon.ChainFactorization.CollarAlgebra
import Canon.HomologyTheories.Proofs.Currying.Basic
import Canon.HomologyTheories.Proofs.Currying.Invertible
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.FunctorTransformations
import Canon.Lemmas.InfinityCat.FunTensorRestriction
import Canon.Lemmas.InfinityCat.SymmetricMonoidal

/-!
# Restriction along an equivalence of symmetric monoidal ∞-categories

A transformation of maps over pointed finite sets whose two ends are symmetric monoidal acts on
symmetric monoidal functors by precomposition, invertibly if it is invertible.  So restriction
along a symmetric monoidal functor with an inverse over pointed finite sets is an equivalence.

## Main results

* `FieldTheoryResults.DefectTriple.isEquivalence_funTensor_restriction`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {C D V : SSet.{u}} {p : C ⟶ NFin.{u}} {p' : D ⟶ NFin.{u}} {q : V ⟶ NFin.{u}}

/-- Every vertex of a cylinder lies at one of its two ends. -/
theorem exists_end_eq {K : SSet.{u}} (y : (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
    ∃ x : K _⦋0⦌, (ι₀ : K ⟶ K ⊗ Δ[1]).app _ x = y ∨ (ι₁ : K ⟶ K ⊗ Δ[1]).app _ x = y := by
  obtain ⟨x, t⟩ := y
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  fin_cases i
  · exact ⟨x, Or.inl (ι₀_app_zero x)⟩
  · exact ⟨x, Or.inr (ι₁_app_zero x)⟩

/-- A transformation over pointed finite sets between symmetric monoidal functors acts on
symmetric monoidal functors by precomposition, invertibly if it is invertible. -/
theorem exists_transformation_funTensor [InnerFibration q] [Quasicategory V] {a b : C ⟶ D}
    (ha : IsSymMonFunctor p p' a) (hb : IsSymMonFunctor p p' b) (H : C ⊗ Δ[1] ⟶ D)
    (H₀ : ι₀ ≫ H = a) (H₁ : ι₁ ≫ H = b) (hH : H ≫ p' = fst C Δ[1] ≫ p)
    (hi : IsInvertibleTransformation H) :
    AreNaturallyEquivalent
      (Subcomplex.lift ((FunTensor p' q).ι ≫ (MonoidalClosed.pre a).app V)
        (range_pre_le_funTensor ha q))
      (Subcomplex.lift ((FunTensor p' q).ι ≫ (MonoidalClosed.pre b).app V)
        (range_pre_le_funTensor hb q)) := by
  let F := (FunTensor p' q : SSet.{u})
  let T : F ⊗ Δ[1] ⟶ (ihom C).obj V :=
    ((FunTensor p' q).ι ▷ Δ[1]) ≫ precompTransformation V H
  have he₀ : ι₀ ≫ T = (FunTensor p' q).ι ≫ (MonoidalClosed.pre a).app V := by
    rw [ι₀_comp_assoc, ← H₀]
    exact congrArg ((FunTensor p' q).ι ≫ ·) (lift_const_precompTransformation _ H)
  have he₁ : ι₁ ≫ T = (FunTensor p' q).ι ≫ (MonoidalClosed.pre b).app V := by
    rw [ι₁_comp_assoc, ← H₁]
    exact congrArg ((FunTensor p' q).ι ≫ ·) (lift_const_precompTransformation _ H)
  have hev : MonoidalClosed.uncurry T =
      shuffle C F Δ[1] ≫ (H ▷ F) ≫ MonoidalClosed.uncurry (FunTensor p' q).ι := by
    simp only [T, precompTransformation]
    rw [MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_eq, ← whisker_exchange_assoc]
    simp only [← Category.assoc]
    refine congrArg (· ≫ (ihom.ev D).app V) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
      simp [shuffle] <;> rfl
  have hT : MonoidalClosed.uncurry T ≫ q = fst _ _ ≫ p := by
    rw [hev, Category.assoc, Category.assoc, HomologyTheories.uncurry_funTensor_ι_comp,
      whiskerRight_fst_assoc, hH]
    simp [shuffle]
  have hle : Subcomplex.range T ≤ FunTensor p q := by
    refine le_inf ?_ (range_le_fullSubcomplex _ fun y => ?_)
    · rw [← MonoidalClosed.curry_uncurry T]
      exact HomologyTheories.range_curry_le_fibre q p _ hT
    · obtain ⟨x, rfl | rfl⟩ := exists_end_eq y
      · have h := ((range_pre_le_funTensor ha q) _ ⟨x, rfl⟩).2
        rw [← he₀] at h
        exact (vertex_mem_fullSubcomplex_iff _).1 h
      · have h := ((range_pre_le_funTensor hb q) _ ⟨x, rfl⟩).2
        rw [← he₁] at h
        exact (vertex_mem_fullSubcomplex_iff _).1 h
  refine ⟨Subcomplex.lift T hle, ?_, ?_, ?_⟩
  · rw [← cancel_mono (FunTensor p q).ι, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι, he₀]
  · rw [← cancel_mono (FunTensor p q).ι, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι, he₁]
  · refine HomologyTheories.isInvertibleTransformation_funTensor _ ?_
    rintro ⟨c, x⟩
    rw [Subcomplex.lift_ι, hev]
    let ev : D ⟶ V := lift (𝟙 D) (SSet.const x) ≫ MonoidalClosed.uncurry (FunTensor p' q).ι
    obtain ⟨g, l, ⟨σ⟩, ⟨τ⟩⟩ := hi c
    have hev' : IsInvertibleEdge
        ((Edge.mk' (SSet.yonedaEquiv (lift (SSet.const c) (𝟙 Δ[1]) ≫ H))).map ev) :=
      ⟨g.map ev, l.map ev, ⟨(σ.map ev).ofEq rfl rfl (by rw [Edge.map_id])⟩,
        ⟨(τ.map ev).ofEq rfl rfl (by rw [Edge.map_id])⟩⟩
    refine isInvertibleEdge_of_edge_eq ?_ hev'
    refine ((SSet.yonedaEquiv_comp _ ev).symm.trans (congrArg SSet.yonedaEquiv ?_) :)
    simp only [ev, ← Category.assoc]
    refine congrArg (· ≫ MonoidalClosed.uncurry (FunTensor p' q).ι)
      (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp [shuffle, SSet.comp_const, F] <;> rfl

/-- **Restriction along a symmetric monoidal functor with an inverse over pointed finite sets
is an equivalence of ∞-categories of symmetric monoidal functors.** -/
theorem isEquivalence_funTensor_restriction [InnerFibration q] [Quasicategory V]
    {f : C ⟶ D} {g : D ⟶ C} (hf : IsSymMonFunctor p p' f) (hg : IsSymMonFunctor p' p g)
    (H : C ⊗ Δ[1] ⟶ C) (H₀ : ι₀ ≫ H = f ≫ g) (H₁ : ι₁ ≫ H = 𝟙 C)
    (Hp : H ≫ p = fst C Δ[1] ≫ p) (hH : IsInvertibleTransformation H)
    (K : D ⊗ Δ[1] ⟶ D) (K₀ : ι₀ ≫ K = g ≫ f) (K₁ : ι₁ ≫ K = 𝟙 D)
    (Kp : K ≫ p' = fst D Δ[1] ≫ p') (hK : IsInvertibleTransformation K)
    {R : (FunTensor p' q : SSet.{u}) ⟶ (FunTensor p q : SSet.{u})}
    (hR : R ≫ (FunTensor p q).ι = (FunTensor p' q).ι ≫ (MonoidalClosed.pre f).app V) :
    IsEquivalence R := by
  let S := Subcomplex.lift ((FunTensor p q).ι ≫ (MonoidalClosed.pre g).app V)
    (range_pre_le_funTensor hg q)
  have hid : ∀ {X : SSet.{u}} {r : X ⟶ NFin.{u}}, IsSymMonFunctor r r (𝟙 X) := fun {X r} =>
    ⟨Category.id_comp r, fun e he => he⟩
  have hfg : IsSymMonFunctor p p (f ≫ g) :=
    ⟨by rw [Category.assoc, hg.1, hf.1], fun e he => hg.2 _ (hf.2 e he)⟩
  have hgf : IsSymMonFunctor p' p' (g ≫ f) :=
    ⟨by rw [Category.assoc, hf.1, hg.1], fun e he => hf.2 _ (hg.2 e he)⟩
  refine ⟨inferInstance, inferInstance, S, ?_, ?_⟩
  · have h := (exists_transformation_funTensor (q := q) hgf hid K K₀ K₁ Kp hK).symm
    convert h using 1
    all_goals
      rw [← cancel_mono (FunTensor p' q).ι]
      simp [S, MonoidalClosed.pre_id, MonoidalClosed.pre_map, reassoc_of% hR]
  · have h := exists_transformation_funTensor (q := q) hfg hid H H₀ H₁ Hp hH
    convert h using 1
    all_goals
      rw [← cancel_mono (FunTensor p q).ι]
      simp [S, MonoidalClosed.pre_id, MonoidalClosed.pre_map, hR]

end FieldTheoryResults.DefectTriple

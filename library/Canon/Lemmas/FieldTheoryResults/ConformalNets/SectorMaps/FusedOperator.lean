/-
Maps of Connes fusions over isomorphisms of the three algebras.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.CanonicalUnitary
import Canon.Lemmas.VonNeumann.ConnesFusion.Functoriality
import Canon.Lemmas.VonNeumann.ConnesFusion.PullMiddle

/-!
# Fused operators over isomorphisms of the algebras

Two maps that intertwine the actions of the middle algebra along an isomorphism have exactly one
fused operator over a unitary of the standard spaces. It intertwines the outer actions along any
maps of the outer algebras along which the two maps do, fused operators compose, and those of
isometries are isometries.

## Main results

* `FieldTheoryResults.ConformalNets.exists_isFusedOperator`, `FieldTheoryResults.ConformalNets.IsFusedOperator.unique`:
  existence and uniqueness.
* `FieldTheoryResults.ConformalNets.IsFusedOperator.comp_left`,
  `FieldTheoryResults.ConformalNets.IsFusedOperator.comp_right`: the outer actions.
* `FieldTheoryResults.ConformalNets.IsFusedOperator.norm_apply`: fused operators of isometries.
-/

open VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet
open scoped InnerProductSpace

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {M M' M'' N N' N'' P P' P'' : VonNeumannAlgCat.{0}} {S : StandardForm N.alg}
  {S' : StandardForm N'.alg} {S'' : StandardForm N''.alg} {X : Bimodule M.alg N.alg}
  {Y : Bimodule N.alg P.alg} {X' : Bimodule M'.alg N'.alg} {Y' : Bimodule N'.alg P'.alg}
  {X'' : Bimodule M''.alg N''.alg} {Y'' : Bimodule N''.alg P''.alg}
  {R : RelativeTensorProduct S X Y} {R' : RelativeTensorProduct S' X' Y'}
  {R'' : RelativeTensorProduct S'' X'' Y''}
  {σ : NormalStarAlgHom N.alg N'.alg} {W : S.space ≃ₗᵢ[ℂ] S'.space}
  {f : X.space →L[ℂ] X'.space} {g : Y.space →L[ℂ] Y'.space}

/-- A bounded vector goes along a map over `σ` to a bounded vector. -/
theorem exists_boundedVector_over (hσ : Function.Bijective σ.toStarAlgHom)
    (hW : ∀ n v, W ((S.right n).unop v) = (S'.right (σ n)).unop (W v))
    (hf : ∀ n, f ∘L (X.right n).unop = (X'.right (σ n)).unop ∘L f) (ξ : S.boundedVectors X) :
    ∃ ξ' : S'.boundedVectors X', ∀ v, ξ'.1 (W v) = f (ξ.1 v) := by
  refine ⟨⟨f ∘L ξ.1 ∘L (W.symm : S'.space →L[ℂ] S.space), mem_boundedVectors.2 fun y =>
    ContinuousLinearMap.ext fun w => ?_⟩, fun v => ?_⟩
  · obtain ⟨n, rfl⟩ := hσ.2 y
    obtain ⟨v, rfl⟩ := W.surjective w
    show f (ξ.1 (W.symm ((S'.right (σ n)).unop (W v)))) =
      (X'.right (σ n)).unop (f (ξ.1 (W.symm (W v))))
    rw [← hW, W.symm_apply_apply, W.symm_apply_apply]
    exact (congrArg f (DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 n) v)).trans
      (DFunLike.congr_fun (hf n) _)
  · show f (ξ.1 (W.symm (W v))) = _
    rw [W.symm_apply_apply]

/-- A fused operator reaches a bounded vector for each one. -/
theorem IsFusedOperator.exists_boundedVector {T : R.toBimodule.space →L[ℂ] R'.toBimodule.space}
    (hT : IsFusedOperator σ R R' W f g T) (ξ : S.boundedVectors X) :
    ∃ ξ' : S'.boundedVectors X', ∀ v, ξ'.1 (W v) = f (ξ.1 v) :=
  exists_boundedVector_over hT.bijective hT.isCanonicalUnitary.right hT.first_linear ξ

/-- **A fused operator is unique.** -/
theorem IsFusedOperator.unique {T T' : R.toBimodule.space →L[ℂ] R'.toBimodule.space}
    (hT : IsFusedOperator σ R R' W f g T) (hT' : IsFusedOperator σ R R' W f g T') : T = T' :=
  R.ext_tmul fun ξ η => by
    obtain ⟨ξ', hξ⟩ := hT.exists_boundedVector ξ
    rw [hT.map_tmul ξ ξ' η hξ, hT'.map_tmul ξ ξ' η hξ]

/-- A fused operator intertwines the left actions along a map along which `f` does. -/
theorem IsFusedOperator.comp_left {T : R.toBimodule.space →L[ℂ] R'.toBimodule.space}
    (hT : IsFusedOperator σ R R' W f g T) {m : M.Elements} {m' : M'.Elements}
    (hm : f ∘L X.left m = X'.left m' ∘L f) :
    T ∘L R.toBimodule.left m = R'.toBimodule.left m' ∘L T := by
  refine R.ext_tmul fun ξ η => ?_
  obtain ⟨ξ', hξ⟩ := hT.exists_boundedVector ξ
  show T (R.toBimodule.left m (R.tmul ξ η)) = R'.toBimodule.left m' (T (R.tmul ξ η))
  rw [R.left_tmul_comp, hT.map_tmul ξ ξ' η hξ, R'.left_tmul_comp]
  exact hT.map_tmul _ _ η fun v => (congrArg (X'.left m') (hξ v)).trans
    (DFunLike.congr_fun hm (ξ.1 v)).symm

/-- A fused operator intertwines the right actions along a map along which `g` does. -/
theorem IsFusedOperator.comp_right {T : R.toBimodule.space →L[ℂ] R'.toBimodule.space}
    (hT : IsFusedOperator σ R R' W f g T) {z : P.Elements} {z' : P'.Elements}
    (hz : g ∘L (Y.right z).unop = (Y'.right z').unop ∘L g) :
    T ∘L (R.toBimodule.right z).unop = (R'.toBimodule.right z').unop ∘L T := by
  refine R.ext_tmul fun ξ η => ?_
  obtain ⟨ξ', hξ⟩ := hT.exists_boundedVector ξ
  show T ((R.toBimodule.right z).unop (R.tmul ξ η)) =
    (R'.toBimodule.right z').unop (T (R.tmul ξ η))
  rw [R.tmul_right, hT.map_tmul ξ ξ' η hξ, hT.map_tmul ξ ξ' _ hξ, R'.tmul_right]
  exact congrArg (R'.tmul ξ') (DFunLike.congr_fun hz η)

/-- Fused operators compose. -/
theorem IsFusedOperator.comp {σ' : NormalStarAlgHom N'.alg N''.alg}
    {W' : S'.space ≃ₗᵢ[ℂ] S''.space}
    {f' : X'.space →L[ℂ] X''.space} {g' : Y'.space →L[ℂ] Y''.space}
    {T : R.toBimodule.space →L[ℂ] R'.toBimodule.space}
    {T' : R'.toBimodule.space →L[ℂ] R''.toBimodule.space}
    (hT : IsFusedOperator σ R R' W f g T) (hT' : IsFusedOperator σ' R' R'' W' f' g' T') :
    IsFusedOperator (σ'.comp σ) R R'' (W.trans W') (f' ∘L f) (g' ∘L g) (T' ∘L T) where
  bijective := hT'.bijective.comp hT.bijective
  isCanonicalUnitary := hT.isCanonicalUnitary.trans hT'.isCanonicalUnitary
  first_linear n := ContinuousLinearMap.ext fun v => (congrArg f'
    (DFunLike.congr_fun (hT.first_linear n) v)).trans (DFunLike.congr_fun (hT'.first_linear _) _)
  second_linear n := ContinuousLinearMap.ext fun v => (congrArg g'
    (DFunLike.congr_fun (hT.second_linear n) v)).trans
      (DFunLike.congr_fun (hT'.second_linear _) _)
  map_tmul ξ ξ'' η h := by
    obtain ⟨ξ', hξ⟩ := hT.exists_boundedVector ξ
    refine (congrArg T' (hT.map_tmul ξ ξ' η hξ)).trans (hT'.map_tmul ξ' ξ'' _ fun w => ?_)
    obtain ⟨v, rfl⟩ := W.surjective w
    exact (h v).trans (congrArg f' (hξ v)).symm

/-- **A fused operator of two isometries is an isometry.** -/
theorem IsFusedOperator.norm_apply {T : R.toBimodule.space →L[ℂ] R'.toBimodule.space}
    (hf : ∀ u v, ⟪f u, f v⟫_ℂ = ⟪u, v⟫_ℂ) (hg : ∀ u v, ⟪g u, g v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hT : IsFusedOperator σ R R' W f g T) (w : R.toBimodule.space) : ‖T w‖ = ‖w‖ := by
  have key : ∀ ξ η k l, ⟪T (R.tmul ξ k), T (R.tmul η l)⟫_ℂ = ⟪R.tmul ξ k, R.tmul η l⟫_ℂ :=
    fun ξ η k l => by
    obtain ⟨ξ', hξ⟩ := hT.exists_boundedVector ξ
    obtain ⟨η', hη⟩ := hT.exists_boundedVector η
    have hN : σ (innerN ξ η) = innerN ξ' η' :=
      S'.rep_injective <| ContinuousLinearMap.ext fun a => ext_inner_left ℂ fun b => by
        obtain ⟨a, rfl⟩ := W.surjective a
        obtain ⟨b, rfl⟩ := W.surjective b
        rw [← hT.isCanonicalUnitary.1, W.inner_map_map, inner_rep_innerN, inner_rep_innerN, hξ,
          hη, hf]
    rw [hT.map_tmul ξ ξ' k hξ, hT.map_tmul η η' l hη, R.inner_tmul, R'.inner_tmul, ← hN, ← hg]
    exact congrArg _ (DFunLike.congr_fun (hT.second_linear _) l).symm
  have h : ∀ a b, ⟪T a, T b⟫_ℂ = ⟪a, b⟫_ℂ := fun a b => by
    have e : ∀ ξ k, innerSL ℂ (T (R.tmul ξ k)) ∘L T = innerSL ℂ (R.tmul ξ k) := fun ξ k =>
      ContinuousLinearMap.ext_on R.dense_span (by
        rintro _ ⟨⟨η, l⟩, rfl⟩
        exact key ξ η k l)
    have e' : innerSL ℂ (T a) ∘L T = innerSL ℂ a := ContinuousLinearMap.ext_on R.dense_span (by
      rintro _ ⟨⟨η, l⟩, rfl⟩
      show ⟪T a, T (R.tmul η l)⟫_ℂ = ⟪a, R.tmul η l⟫_ℂ
      rw [← inner_conj_symm, ← inner_conj_symm a]
      exact congrArg _ (DFunLike.congr_fun (e η l) a))
    exact DFunLike.congr_fun e' b
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), h]

/-- A map of a Connes fusion given on elementary vectors by module maps of the two factors is
fused from them. -/
theorem isFusedOperator_of_linear {Y' : Bimodule N.alg P'.alg} {X' : Bimodule M'.alg N.alg}
    {R' : RelativeTensorProduct S X' Y'} {f : X.space →L[ℂ] X'.space}
    {g : Y.space →L[ℂ] Y'.space} {T : R.toBimodule.space →L[ℂ] R'.toBimodule.space}
    (hf : ∀ n, f ∘L (X.right n).unop = (X'.right n).unop ∘L f)
    (hg : ∀ n, g ∘L Y.left n = Y'.left n ∘L g)
    (h : ∀ (ξ : S.boundedVectors X) (ξ' : S.boundedVectors X') η,
      (∀ v, ξ'.1 v = f (ξ.1 v)) → T (R.tmul ξ η) = R'.tmul ξ' (g η)) :
    IsFusedOperator (NormalStarAlgHom.id N.alg) R R' (LinearIsometryEquiv.refl ℂ _) f g T :=
  ⟨Function.bijective_id, isCanonicalUnitary_id S, hf, hg, h⟩

/-- The identity is fused from identities. -/
theorem isFusedOperator_id (R : RelativeTensorProduct S X Y) :
    IsFusedOperator (NormalStarAlgHom.id N.alg) R R (LinearIsometryEquiv.refl ℂ _)
      (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _) :=
  isFusedOperator_of_linear (fun _ => rfl) (fun _ => rfl) fun ξ ξ' η h => by
    rw [show ξ' = ξ from Subtype.ext (ContinuousLinearMap.ext h)]
    rfl

/-- A bimodule read through homomorphisms of both algebras. -/
def readBimodule (α : NormalStarAlgHom M.alg M'.alg) (β : NormalStarAlgHom P.alg P'.alg)
    (X : Bimodule M'.alg P'.alg) : Bimodule M.alg P.alg where
  space := X.space
  left := X.left.comp α.toStarAlgHom
  right := X.right.comp β.toStarAlgHom
  left_normal := X.left_normal.comp α
  right_normal := X.right_normal.comp β
  left_right_comm _ _ := X.left_right_comm _ _

/-- **Two maps over an isomorphism of the middle algebras have a fused operator.** -/
theorem exists_isFusedOperator (R : RelativeTensorProduct S X Y)
    (R' : RelativeTensorProduct S' X' Y') (α : NormalStarAlgHom M.alg M'.alg)
    (β : NormalStarAlgHom P.alg P'.alg) (hσ : Function.Bijective σ.toStarAlgHom)
    (hU : IsCanonicalUnitary S S' σ W)
    (hf : ∀ n, f ∘L (X.right n).unop = (X'.right (σ n)).unop ∘L f)
    (hg : ∀ n, g ∘L Y.left n = Y'.left (σ n) ∘L g) :
    ∃ T, IsFusedOperator σ R R' W f g T := by
  have hl := hU.1
  have hW := hU.right
  let X₁ : Bimodule M.alg N.alg := readBimodule α σ X'
  let Y₁ : Bimodule N.alg P.alg := readBimodule σ β Y'
  obtain ⟨R₀⟩ := S.nonempty_relativeTensorProduct X₁ Y
  obtain ⟨R₁⟩ := S.nonempty_relativeTensorProduct X₁ Y₁
  let c : S.boundedVectors X₁ → S'.boundedVectors X' := fun ξ =>
    (exists_boundedVector_over (f := ContinuousLinearMap.id ℂ X'.space) (X := X₁) hσ hW
      (fun _ => rfl) ξ).choose
  have hc : ∀ (ξ : S.boundedVectors X₁) v, (c ξ).1 (W v) = ξ.1 v := fun ξ =>
    (exists_boundedVector_over (f := ContinuousLinearMap.id ℂ X'.space) (X := X₁) hσ hW
      (fun _ => rfl) ξ).choose_spec
  have hcu : ∀ (ξ : S.boundedVectors X₁) (ξ' : S'.boundedVectors X'),
      (∀ v, ξ'.1 (W v) = ξ.1 v) → ξ' = c ξ := fun ξ ξ' h =>
    Subtype.ext <| ContinuousLinearMap.ext fun w => by
      obtain ⟨v, rfl⟩ := W.surjective w
      rw [h, hc]
  have hN : ∀ ξ η, σ (innerN ξ η) = innerN (c ξ) (c η) := fun ξ η =>
    S'.rep_injective <| ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun u => by
      obtain ⟨v, rfl⟩ := W.surjective w
      obtain ⟨u, rfl⟩ := W.surjective u
      rw [← hl, W.inner_map_map, inner_rep_innerN, inner_rep_innerN, hc, hc]
      rfl
  obtain ⟨e, he⟩ := exists_unitary_of_inner_eq
    (fun p : S.boundedVectors X₁ × Y₁.space => R₁.tmul p.1 p.2)
    (fun p : S.boundedVectors X₁ × Y₁.space => R'.tmul (c p.1) p.2)
    (fun p q => (R₁.inner_tmul _ _ _ _).trans <| Eq.trans
      (congrArg (fun n => ⟪(p.2 : Y'.space), Y'.left n q.2⟫_ℂ) (hN p.1 q.1))
      (R'.inner_tmul _ _ _ _).symm) R₁.dense_span
    (R'.dense_span.mono <| Submodule.span_mono <| by
      rintro _ ⟨⟨ξ', y⟩, rfl⟩
      refine ⟨(⟨ξ'.1 ∘L (W : S.space →L[ℂ] S'.space), mem_boundedVectors.2 fun n =>
        ContinuousLinearMap.ext fun v => ?_⟩, y), ?_⟩
      · show ξ'.1 (W ((S.right n).unop v)) = (X'.right (σ n)).unop (ξ'.1 (W v))
        rw [hW]
        exact DFunLike.congr_fun (mem_boundedVectors.1 ξ'.2 (σ n)) (W v)
      · exact congrArg (fun ξ => R'.tmul ξ y) (hcu _ ξ' fun _ => rfl).symm)
  refine ⟨(e : R₁.toBimodule.space →L[ℂ] R'.toBimodule.space) ∘L
    R₀.mapSecond R₁ g (fun n => hg n) ∘L R.mapFirst R₀ f (fun n => hf n),
    hσ, hU, hf, hg, fun ξ ξ' η h => ?_⟩
  refine (congrArg (fun z => e (R₀.mapSecond R₁ g (fun n => hg n) z))
    (R.mapFirst_tmul R₀ f (fun n => hf n) ξ η)).trans <|
      (congrArg e (R₀.mapSecond_tmul R₁ g (fun n => hg n) _ η)).trans ?_
  exact (he (_, g η)).trans (congrArg (fun ζ => R'.tmul ζ (g η)) (hcu _ ξ' h).symm)

end FieldTheoryResults.ConformalNets

end

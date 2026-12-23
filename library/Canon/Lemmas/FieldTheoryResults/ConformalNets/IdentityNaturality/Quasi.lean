/-
Fusion with a standard module on either side, as unitaries.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.FusedOperator
import Canon.Lemmas.VonNeumann.ConnesFusion.Invertible
import Canon.Lemmas.VonNeumann.TransposeBimodule.Fusion

/-!
# Fusion with a standard module on either side

If `X` is the standard space as a right module by `U`, then `η ↦ U ⊠ η` identifies `Y` with
`X ⊠ Y`; if `Y` is the standard space as a left module by `V`, then `ξ v ↦ ξ ⊠ V v` identifies `X`
with it. Read into a space `L` that is the fusion by a unitary, these are the quasi-identity of
fusion with the vacuum and the twisted top and bottom identities. Each is unique and natural in
fused operators.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsFirstUnit`, `FieldTheoryResults.ConformalNets.IsSecondUnit`: the unitaries.

## Main results

* `FieldTheoryResults.ConformalNets.exists_isFirstUnit`, `FieldTheoryResults.ConformalNets.exists_isSecondUnit`:
  they exist.
* `FieldTheoryResults.ConformalNets.IsFirstUnit.natural`, `FieldTheoryResults.ConformalNets.IsSecondUnit.natural`:
  they are natural.
-/

open VonNeumannAlgebra

noncomputable section

namespace FieldTheoryResults.ConformalNets

variable {M M' N N' P P' : VonNeumannAlgCat.{0}} {S : StandardForm N.alg}
  {S' : StandardForm N'.alg} {X : Bimodule M.alg N.alg} {Y : Bimodule N.alg P.alg}
  {X' : Bimodule M'.alg N'.alg} {Y' : Bimodule N'.alg P'.alg}
  {L L' : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [NormedAddCommGroup L']
  [InnerProductSpace ℂ L']

section First

variable {U : S.space ≃ₗᵢ[ℂ] X.space} {U' : S'.space ≃ₗᵢ[ℂ] X'.space}
  {R : RelativeTensorProduct S X Y} {R' : RelativeTensorProduct S' X' Y'}
  {i : R.toBimodule.space ≃ₗᵢ[ℂ] L} {i' : R'.toBimodule.space ≃ₗᵢ[ℂ] L'}
  {Υ : Y.space ≃ₗᵢ[ℂ] L} {Υ' : Y'.space ≃ₗᵢ[ℂ] L'}

/-- The bounded vector of a unitary that respects the right actions. -/
def unitVector (U : S.space ≃ₗᵢ[ℂ] X.space)
    (hU : ∀ y v, U ((S.right y).unop v) = (X.right y).unop (U v)) : S.boundedVectors X :=
  ⟨(U : S.space →L[ℂ] X.space), StandardForm.mem_boundedVectors.2 fun y =>
    ContinuousLinearMap.ext fun v => hU y v⟩

/-- `Υ` sends `n η` to `ξ ⊠ η` for the bounded vector `ξ = U n`. -/
def IsFirstUnit (U : S.space ≃ₗᵢ[ℂ] X.space) (R : RelativeTensorProduct S X Y)
    (i : R.toBimodule.space ≃ₗᵢ[ℂ] L) (Υ : Y.space ≃ₗᵢ[ℂ] L) : Prop :=
  ∀ (ξ : S.boundedVectors X) n η, (∀ v, U (S.rep n v) = ξ.1 v) →
    Υ (Y.left n η) = i (R.tmul ξ η)

/-- A unitary that respects the right actions gives a first unit. -/
theorem exists_isFirstUnit (hU : ∀ y v, U ((S.right y).unop v) = (X.right y).unop (U v))
    (R : RelativeTensorProduct S X Y) (i : R.toBimodule.space ≃ₗᵢ[ℂ] L) :
    ∃ Υ, IsFirstUnit U R i Υ := by
  obtain ⟨e, he, -⟩ := (RelativeTensorProduct.ofUnitaryFirst (X := X) U hU Y).exists_iso R
  refine ⟨e.trans i, fun ξ n η h => congrArg i (Eq.trans ?_ (he ξ η))⟩
  show e (Y.left n η) = e (Y.left (S.coord (X := X) U hU ξ) η)
  rw [S.coord_eq (X := X) U hU h]

/-- The first unit sends `η` to `U ⊠ η`. -/
theorem IsFirstUnit.apply (h : IsFirstUnit U R i Υ)
    (hU : ∀ y v, U ((S.right y).unop v) = (X.right y).unop (U v)) (η : Y.space) :
    Υ η = i (R.tmul (unitVector U hU) η) := by
  have := h (unitVector U hU) 1 η fun v => by rw [map_one]; rfl
  rw [map_one] at this
  exact this

/-- The first unit is unique. -/
theorem IsFirstUnit.unique {Υ₁ : Y.space ≃ₗᵢ[ℂ] L} (h : IsFirstUnit U R i Υ)
    (h₁ : IsFirstUnit U R i Υ₁)
    (hU : ∀ y v, U ((S.right y).unop v) = (X.right y).unop (U v)) : Υ = Υ₁ :=
  LinearIsometryEquiv.ext fun η => (h.apply hU η).trans (h₁.apply hU η).symm

/-- **The first unit is natural**: a fused operator carries one to the other when its first
operator carries `U` to `U'` over the unitary of the standard spaces. -/
theorem IsFirstUnit.natural (h : IsFirstUnit U R i Υ) (h' : IsFirstUnit U' R' i' Υ')
    (hU : ∀ y v, U ((S.right y).unop v) = (X.right y).unop (U v))
    (hU' : ∀ y v, U' ((S'.right y).unop v) = (X'.right y).unop (U' v))
    {σ : NormalStarAlgHom N.alg N'.alg} {W : S.space ≃ₗᵢ[ℂ] S'.space} {f : X.space →L[ℂ] X'.space}
    (hf : ∀ v, f (U v) = U' (W v)) {g : Y.space →L[ℂ] Y'.space} {T : L →L[ℂ] L'}
    (hT : IsFusedOperator σ R R' W f g
      ((i'.symm.toContinuousLinearEquiv : L' →L[ℂ] R'.toBimodule.space) ∘L
        T ∘L (i.toContinuousLinearEquiv : R.toBimodule.space →L[ℂ] L)))
    (η : Y.space) : T (Υ η) = Υ' (g η) := by
  rw [h.apply hU, h'.apply hU']
  exact i'.symm_apply_eq.1
    (hT.map_tmul (unitVector U hU) (unitVector U' hU') η fun v => (hf v).symm)

/-- An operator of the first space acts through its coordinate. -/
theorem IsFirstUnit.apply_first (h : IsFirstUnit U R i Υ)
    (hU : ∀ y v, U ((S.right y).unop v) = (X.right y).unop (U v))
    {a : X.space →L[ℂ] X.space} (ha : a ∘L (U : S.space →L[ℂ] X.space) ∈ S.boundedVectors X)
    {n} (hn : ∀ v, U (S.rep n v) = a (U v)) {T : L →L[ℂ] L}
    (hT : ∀ (ξ ξ' : S.boundedVectors X) (η : Y.space),
      (ξ'.1 : S.space →L[ℂ] X.space) = a ∘L (ξ.1 : S.space →L[ℂ] X.space) →
        i.symm (T (i (R.tmul ξ η))) = R.tmul ξ' η) (η : Y.space) :
    T (Υ η) = Υ (Y.left n η) := by
  rw [h.apply hU, h ⟨_, ha⟩ n η hn]
  exact i.symm_apply_eq.1 (hT (unitVector U hU) ⟨_, ha⟩ η rfl)

/-- An operator of the second space acts as it is. -/
theorem IsFirstUnit.apply_second (h : IsFirstUnit U R i Υ)
    (hU : ∀ y v, U ((S.right y).unop v) = (X.right y).unop (U v))
    {b : Y.space →L[ℂ] Y.space} {T : L →L[ℂ] L}
    (hT : ∀ (ξ : S.boundedVectors X) (η : Y.space), i.symm (T (i (R.tmul ξ η))) = R.tmul ξ (b η))
    (η : Y.space) : T (Υ η) = Υ (b η) := by
  rw [h.apply hU, h.apply hU]
  exact i.symm_apply_eq.1 (hT (unitVector U hU) η)

/-- Read into a bimodule, the first unit respects the left action through the homomorphism by
which `X` acts on the standard space, and the right action as it is. -/
theorem IsFirstUnit.intertwines {Z : Bimodule M.alg P.alg}
    {j : R.toBimodule.space ≃ₗᵢ[ℂ] Z.space} {Υ : Y.space ≃ₗᵢ[ℂ] Z.space}
    (h : IsFirstUnit U R j Υ) (hU : ∀ y v, U ((S.right y).unop v) = (X.right y).unop (U v))
    (hj : IsBimoduleUnitary R.toBimodule Z j) {x : M.alg.toStarSubalgebra}
    {n : N.alg.toStarSubalgebra} (hn : ∀ v, U (S.rep n v) = X.left x (U v)) (η : Y.space) :
    Υ (Y.left n η) = Z.left x (Υ η) ∧
      ∀ z, Υ ((Y.right z).unop η) = (Z.right z).unop (Υ η) := by
  refine ⟨(h.apply_first hU
    (S.boundedVectorsComp (X.left x) (ConnesFusion.left_comp_right X x) (unitVector U hU)).2 hn
    (T := Z.left x) (fun ξ ξ' η hξ => ?_) η).symm,
    fun z => (h.apply_second hU (T := (Z.right z).unop) (fun ξ η => ?_) η).symm⟩
  · rw [← hj.1, LinearIsometryEquiv.symm_apply_apply]
    exact R.left_tmul x ξ ξ' η hξ
  · rw [← hj.2, LinearIsometryEquiv.symm_apply_apply]
    exact R.tmul_right z ξ η

end First

section Second

variable {V : S.space ≃ₗᵢ[ℂ] Y.space} {V' : S'.space ≃ₗᵢ[ℂ] Y'.space}
  {R : RelativeTensorProduct S X Y} {R' : RelativeTensorProduct S' X' Y'}
  {i : R.toBimodule.space ≃ₗᵢ[ℂ] L} {i' : R'.toBimodule.space ≃ₗᵢ[ℂ] L'}
  {Υ : X.space ≃ₗᵢ[ℂ] L} {Υ' : X'.space ≃ₗᵢ[ℂ] L'}

/-- `Υ` sends `ξ v` to `ξ ⊠ V v`. -/
def IsSecondUnit (V : S.space ≃ₗᵢ[ℂ] Y.space) (R : RelativeTensorProduct S X Y)
    (i : R.toBimodule.space ≃ₗᵢ[ℂ] L) (Υ : X.space ≃ₗᵢ[ℂ] L) : Prop :=
  ∀ (ξ : S.boundedVectors X) v, Υ (ξ.1 v) = i (R.tmul ξ (V v))

/-- A unitary that respects the left actions gives a second unit. -/
theorem exists_isSecondUnit (hV : ∀ n v, V (S.rep n v) = Y.left n (V v))
    (R : RelativeTensorProduct S X Y) (i : R.toBimodule.space ≃ₗᵢ[ℂ] L) :
    ∃ Υ, IsSecondUnit V R i Υ := by
  obtain ⟨e, he, -⟩ :=
    (RelativeTensorProduct.ofUnitarySecond (S := S) X V hV).exists_iso R
  refine ⟨e.trans i, fun ξ v => congrArg i (Eq.trans ?_ (he ξ (V v)))⟩
  show e (ξ.1 v) = e (ξ.1 (V.symm (V v)))
  rw [V.symm_apply_apply]

/-- The second unit is unique. -/
theorem IsSecondUnit.unique {Υ₁ : X.space ≃ₗᵢ[ℂ] L} (h : IsSecondUnit V R i Υ)
    (h₁ : IsSecondUnit V R i Υ₁) : Υ = Υ₁ :=
  LinearIsometryEquiv.ext fun x => DFunLike.congr_fun
    (StandardForm.ext_boundedRange (T := S) (A := (Υ : X.space →L[ℂ] L))
      (B := (Υ₁ : X.space →L[ℂ] L)) fun ξ v => (h ξ v).trans (h₁ ξ v).symm) x

/-- **The second unit is natural**: a fused operator carries one to the other when its second
operator carries `V` to `V'` over the unitary of the standard spaces. -/
theorem IsSecondUnit.natural (h : IsSecondUnit V R i Υ) (h' : IsSecondUnit V' R' i' Υ')
    {σ : NormalStarAlgHom N.alg N'.alg} {W : S.space ≃ₗᵢ[ℂ] S'.space} {f : X.space →L[ℂ] X'.space}
    {g : Y.space →L[ℂ] Y'.space} (hg : ∀ v, g (V v) = V' (W v)) {T : L →L[ℂ] L'}
    (hT : IsFusedOperator σ R R' W f g
      ((i'.symm.toContinuousLinearEquiv : L' →L[ℂ] R'.toBimodule.space) ∘L
        T ∘L (i.toContinuousLinearEquiv : R.toBimodule.space →L[ℂ] L)))
    (x : X.space) : T (Υ x) = Υ' (f x) := by
  refine DFunLike.congr_fun (StandardForm.ext_boundedRange (T := S)
    (A := T ∘L (Υ : X.space →L[ℂ] L)) (B := (Υ' : X'.space →L[ℂ] L') ∘L f) fun ξ v => ?_) x
  obtain ⟨ξ', hξ'⟩ := hT.exists_boundedVector ξ
  show T (Υ (ξ.1 v)) = Υ' (f (ξ.1 v))
  rw [h ξ v, ← hξ' v, h' ξ' (W v)]
  exact (i'.symm_apply_eq.1 (hT.map_tmul ξ ξ' (V v) hξ')).trans
    (congrArg (fun w => i' (R'.tmul ξ' w)) (hg v))

/-- An operator of the first space acts as it is. -/
theorem IsSecondUnit.apply_first (h : IsSecondUnit V R i Υ) {a : X.space →L[ℂ] X.space}
    (ha : ∀ ξ : S.boundedVectors X,
      a ∘L (ξ.1 : S.space →L[ℂ] X.space) ∈ S.boundedVectors X) {T : L →L[ℂ] L}
    (hT : ∀ (ξ ξ' : S.boundedVectors X) (η : Y.space),
      (ξ'.1 : S.space →L[ℂ] X.space) = a ∘L (ξ.1 : S.space →L[ℂ] X.space) →
        i.symm (T (i (R.tmul ξ η))) = R.tmul ξ' η) (x : X.space) :
    T (Υ x) = Υ (a x) := by
  refine DFunLike.congr_fun (StandardForm.ext_boundedRange (T := S)
    (A := T ∘L (Υ : X.space →L[ℂ] L)) (B := (Υ : X.space →L[ℂ] L) ∘L a) fun ξ v => ?_) x
  show T (Υ (ξ.1 v)) = Υ (a (ξ.1 v))
  rw [h ξ v]
  exact (i.symm_apply_eq.1 (hT ξ ⟨_, ha ξ⟩ (V v) rfl)).trans (h ⟨_, ha ξ⟩ v).symm

/-- An operator of the second space acts through its coordinate. -/
theorem IsSecondUnit.apply_second (h : IsSecondUnit V R i Υ) {b : Y.space →L[ℂ] Y.space}
    {n : N.alg.toStarSubalgebra} (hn : ∀ v, V ((S.right n).unop v) = b (V v)) {T : L →L[ℂ] L}
    (hT : ∀ (ξ : S.boundedVectors X) (η : Y.space), i.symm (T (i (R.tmul ξ η))) = R.tmul ξ (b η))
    (x : X.space) : T (Υ x) = Υ ((X.right n).unop x) := by
  refine DFunLike.congr_fun (StandardForm.ext_boundedRange (T := S)
    (A := T ∘L (Υ : X.space →L[ℂ] L)) (B := (Υ : X.space →L[ℂ] L) ∘L (X.right n).unop)
    fun ξ v => ?_) x
  show T (Υ (ξ.1 v)) = Υ ((X.right n).unop (ξ.1 v))
  rw [show (X.right n).unop (ξ.1 v) = ξ.1 ((S.right n).unop v) from
    (DFunLike.congr_fun (StandardForm.mem_boundedVectors.1 ξ.2 n) v).symm, h ξ v, h ξ, hn]
  exact i.symm_apply_eq.1 (hT ξ (V v))

/-- Read into a bimodule, the second unit respects the left action as it is, and the right action
through the homomorphism by which `Y` acts on the standard space. -/
theorem IsSecondUnit.intertwines {Z : Bimodule M.alg P.alg}
    {j : R.toBimodule.space ≃ₗᵢ[ℂ] Z.space} {Υ : X.space ≃ₗᵢ[ℂ] Z.space}
    (h : IsSecondUnit V R j Υ) (hj : IsBimoduleUnitary R.toBimodule Z j)
    {n : N.alg.toStarSubalgebra} {z : P.alg.toStarSubalgebra}
    (hn : ∀ v, V ((S.right n).unop v) = (Y.right z).unop (V v)) (x : X.space) :
    Υ ((X.right n).unop x) = (Z.right z).unop (Υ x) ∧
      ∀ m, Υ (X.left m x) = Z.left m (Υ x) := by
  refine ⟨DFunLike.congr_fun (StandardForm.ext_boundedRange (T := S)
    (A := (Υ : X.space →L[ℂ] Z.space) ∘L (X.right n).unop)
    (B := (Z.right z).unop ∘L (Υ : X.space →L[ℂ] Z.space)) fun ξ v => ?_) x, fun m =>
    DFunLike.congr_fun (StandardForm.ext_boundedRange (T := S)
      (A := (Υ : X.space →L[ℂ] Z.space) ∘L X.left m)
      (B := Z.left m ∘L (Υ : X.space →L[ℂ] Z.space)) fun ξ v => ?_) x⟩
  · show Υ ((X.right n).unop (ξ.1 v)) = (Z.right z).unop (Υ (ξ.1 v))
    rw [h ξ v, ← hj.2, R.tmul_right, ← hn, ← h ξ]
    exact congrArg Υ (DFunLike.congr_fun (StandardForm.mem_boundedVectors.1 ξ.2 n) v).symm
  · show Υ (X.left m (ξ.1 v)) = Z.left m (Υ (ξ.1 v))
    rw [h ξ v, ← hj.1, R.left_tmul_comp, ← h]
    rfl

end Second

end FieldTheoryResults.ConformalNets

import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil.Universal
import Mathlib.LinearAlgebra.QuadraticForm.Basic

open scoped Manifold ContDiff

namespace InvariantQuadraticFormAgreement

open LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- `Tr` is invariant under the adjoint action: `Tr(Ad g x, Ad g y) = Tr(x, y)` for every
invariant quadratic form on `Lie(G)` (module `Canon.AlgebraicTopology.CharacteristicClass.
ChernWeil.Universal`). No compactness of `G` and no finite dimension of `Lie(G)` is asked.
Catalogue: qt-not-tr-notation-for-the-invariant-quadratic-form. -/
theorem tr_adjoint [LieGroup I ∞ G] (P : InvariantQuadraticForm I G) (g : G)
    (x y : GroupLieAlgebra I G) :
    P.tr (adjoint I G g x) (adjoint I G g y) = P.tr x y := by
  have h := P.2.2 g ![x, y]
  simp only [InvariantQuadraticForm.tr]
  rw [← h]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Polarisation for `Tr` (module `Canon.AlgebraicTopology.CharacteristicClass.ChernWeil.
Universal`): with `Q(x) = Tr(x, x)` the printed quadratic form, `Tr(x, y) = (Q(x + y) - Q(x) -
Q(y)) / 2`; so `Tr(x, y)` is the normalised bilinear form of `Q`, and the unnormalised polar form
`Q(x + y) - Q(x) - Q(y)` is `2 Tr(x, y)`. No compactness of `G` and no finite dimension of
`Lie(G)` is asked.
Catalogue: qt-not-tr-notation-for-the-invariant-quadratic-form. -/
theorem tr_eq_polar [LieGroup I ∞ G] (P : InvariantQuadraticForm I G)
    (x y : GroupLieAlgebra I G) :
    P.tr x y = (P.tr (x + y) (x + y) - P.tr x x - P.tr y y) / 2 := by
  have hupd0 : ∀ a b c : GroupLieAlgebra I G, Function.update ![a, b] 0 c = ![c, b] := by
    intro a b c
    funext i
    fin_cases i <;> rfl
  have hupd1 : ∀ a b c : GroupLieAlgebra I G, Function.update ![a, b] 1 c = ![a, c] := by
    intro a b c
    funext i
    fin_cases i <;> rfl
  have hl : ∀ a b c : GroupLieAlgebra I G, P.tr (a + b) c = P.tr a c + P.tr b c := by
    intro a b c
    have h := (P : MultilinearMap ℝ (fun _ : Fin 2 => GroupLieAlgebra I G) ℝ).map_update_add
      ![a, c] 0 a b
    simp only [hupd0] at h
    exact h
  have hr : ∀ a b c : GroupLieAlgebra I G, P.tr a (b + c) = P.tr a b + P.tr a c := by
    intro a b c
    have h := (P : MultilinearMap ℝ (fun _ : Fin 2 => GroupLieAlgebra I G) ℝ).map_update_add
      ![a, b] 1 b c
    simp only [hupd1] at h
    exact h
  have hs : P.tr y x = P.tr x y := by
    have h := P.2.1 (Equiv.swap 0 1) ![x, y]
    simp only [InvariantQuadraticForm.tr]
    rw [← h]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [hl, hr, hr, hs]
  ring

/-- The dictionary between the carrier and the printed invariant quadratic form (module
`Canon.AlgebraicTopology.CharacteristicClass.ChernWeil.Universal`): the map
`B ↦ (x ↦ B ![x, x])` is an `ℝ`-linear bijection from `invariantForms I G 2` onto the quadratic
forms `Q` on `Lie(G)` with `Q (Ad g x) = Q x` for every `g ∈ G`. The printed `P(x)` is
`B ![x, x]`, not the polar value `B(x, x) = 2 P(x)`; the inverse is Mathlib's
`QuadraticMap.associated` (which uses that `2` is invertible in `ℝ`). No compactness of `G` and
no finite dimension of `Lie(G)` is asked.
Catalogue: qt-not-tr-notation-for-the-invariant-quadratic-form. -/
theorem exists_linearMap_invariantQuadraticForms [LieGroup I ∞ G] :
    ∃ e : invariantForms I G 2 →ₗ[ℝ] QuadraticForm ℝ (GroupLieAlgebra I G),
      (∀ (P : invariantForms I G 2) (x : GroupLieAlgebra I G),
        e P x = (P : MultilinearMap ℝ (fun _ : Fin 2 => GroupLieAlgebra I G) ℝ) ![x, x]) ∧
      Function.Injective e ∧
      Set.range e =
        {Q | ∀ (g : G) (x : GroupLieAlgebra I G), Q (adjoint I G g x) = Q x} := by
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hupd0 : ∀ a b c : GroupLieAlgebra I G, Function.update ![a, b] 0 c = ![c, b] := by
    intro a b c
    funext i
    fin_cases i <;> rfl
  have hupd1 : ∀ a b c : GroupLieAlgebra I G, Function.update ![a, b] 1 c = ![a, c] := by
    intro a b c
    funext i
    fin_cases i <;> rfl
  let B : InvariantQuadraticForm I G → LinearMap.BilinForm ℝ (GroupLieAlgebra I G) := fun P =>
    LinearMap.mk₂ ℝ (fun a b => P.tr a b)
      (fun a b c => by
        have h := (P : MultilinearMap ℝ (fun _ : Fin 2 => GroupLieAlgebra I G) ℝ).map_update_add
          ![a, c] 0 a b
        simp only [hupd0] at h
        exact h)
      (fun r a c => by
        have h := (P : MultilinearMap ℝ (fun _ : Fin 2 => GroupLieAlgebra I G) ℝ).map_update_smul
          ![a, c] 0 r a
        simp only [hupd0] at h
        exact h)
      (fun a b c => by
        have h := (P : MultilinearMap ℝ (fun _ : Fin 2 => GroupLieAlgebra I G) ℝ).map_update_add
          ![a, b] 1 b c
        simp only [hupd1] at h
        exact h)
      (fun r a b => by
        have h := (P : MultilinearMap ℝ (fun _ : Fin 2 => GroupLieAlgebra I G) ℝ).map_update_smul
          ![a, b] 1 r b
        simp only [hupd1] at h
        exact h)
  let e : invariantForms I G 2 →ₗ[ℝ] QuadraticForm ℝ (GroupLieAlgebra I G) :=
    { toFun := fun P => (B P).toQuadraticMap
      map_add' := fun P P' => QuadraticMap.ext fun x => rfl
      map_smul' := fun r P => QuadraticMap.ext fun x => by
        simp only [RingHom.id_apply]
        rfl }
  refine ⟨e, fun P x => rfl, ?_, ?_⟩
  · intro (P : InvariantQuadraticForm I G) (P' : InvariantQuadraticForm I G) h
    have hd : ∀ x, P.tr x x = P'.tr x x := fun x => DFunLike.congr_fun h x
    apply Subtype.ext
    apply MultilinearMap.ext
    intro m
    have hm : m = ![m 0, m 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hm]
    change P.tr (m 0) (m 1) = P'.tr (m 0) (m 1)
    rw [tr_eq_polar P, tr_eq_polar P', hd, hd, hd]
  · apply Set.Subset.antisymm
    · rintro Q ⟨P, rfl⟩ g x
      exact tr_adjoint P g x x
    · intro Q hQ
      let A := QuadraticMap.associatedHom ℝ Q
      let M : MultilinearMap ℝ (fun _ : Fin 2 => GroupLieAlgebra I G) ℝ :=
        MultilinearMap.mk' (fun m => A (m 0) (m 1))
          (fun m i a b => by
            fin_cases i <;> simp [Function.update, map_add, LinearMap.add_apply])
          (fun m i c a => by
            fin_cases i <;> simp [Function.update, map_smul, LinearMap.smul_apply])
      have hmem : M ∈ invariantForms I G 2 := by
        refine ⟨fun σ m => ?_, fun g m => ?_⟩
        · have key : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
            have h := σ.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
            revert h
            generalize σ 0 = a
            generalize σ 1 = b
            fin_cases a <;> fin_cases b <;> simp
          show A (m (σ 0)) (m (σ 1)) = A (m 0) (m 1)
          rcases key with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · rw [h0, h1]
          · rw [h0, h1]
            exact QuadraticMap.associated_isSymm ℝ Q (m 1) (m 0)
        · show A (adjoint I G g (m 0)) (adjoint I G g (m 1)) = A (m 0) (m 1)
          have hQ' : ∀ (g : G) (x : GroupLieAlgebra I G), Q (adjoint I G g x) = Q x := hQ
          simp only [A, QuadraticMap.associated_apply, ← map_add, hQ']
      refine ⟨⟨M, hmem⟩, QuadraticMap.ext fun x => ?_⟩
      show A x x = Q x
      exact QuadraticMap.associated_eq_self_apply ℝ Q x

end InvariantQuadraticFormAgreement

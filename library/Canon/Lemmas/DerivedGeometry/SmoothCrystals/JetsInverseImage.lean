import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImage
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Jets

/-!
# Maps to an inverse image are determined along maps of algebras

Let `R ⟶ S` be smooth, with maps `e : S ⟶ T` such that `T` is flat over `R`. A map of modules over
differential operators to an inverse image of `M` is zero if its values along the maps `e` are zero,
if `M` is supported along an ideal `I` whose inverse image is reduced with components that meet the
maps.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace DerivedGeometry.SmoothCrystals

attribute [local instance] functionsModule

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)]

/-- An operator along the fibres, as an operator. -/
def restrictOperatorScalars (P : differentialOperators R S) : differentialOperators k S :=
  ⟨(P : Module.End R S).restrictScalars k, by
    obtain ⟨n, hn⟩ := P.2
    refine ⟨n, ?_⟩
    have h : ∀ (n : ℕ) (Q : Module.End R S), IsDifferentialOperatorLE S n Q →
        IsDifferentialOperatorLE S n (Q.restrictScalars k : Module.End k S) := fun n => by
      induction n with
      | zero => exact fun Q hQ => hQ
      | succ n ih => exact fun Q hQ a => ih _ (hQ a)
    exact h n _ hn⟩

/-- It acts on the functions of an inverse image. -/
theorem toTensor_restrictOperatorScalars_smul (M : ModuleCat.{u} (differentialOperators k R))
    (P : differentialOperators R S) (x : inverseImageObj S M) :
    toTensor M (restrictOperatorScalars (k := k) P • x) =
      LinearMap.rTensor M (P : Module.End R S) (toTensor M x) := by
  rw [toTensor_smul]
  induction toTensor M x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s m =>
    have h : postcompose k R S (restrictOperatorScalars P) (s ⊗ₜ[R] oneOperator k R) =
        (P : Module.End R S) s ⊗ₜ[R] oneOperator k R := by
      refine transfer_ext fun r => ?_
      rw [contract_postcompose]
      simp only [contractOn_tmul, oneOperator, Module.End.one_apply]
      exact (P : Module.End R S).map_smul r s
    rw [inducedAction_tmul, h, LinearMap.lTensor_tmul, actionMap_apply,
      show toDifferentialOperator k R (oneOperator k R) = 1 from rfl, one_smul,
      LinearMap.rTensor_tmul]

/-- The value along a map of algebras of a map to an inverse image. -/
theorem jet_one_eq_zero_of_map_eq_zero {T : Type u} [CommRing T] [Algebra k T] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] [IsScalarTower k S T]
    [∀ n, Module.Finite S (PrincipalParts k S n)] [∀ n, Module.Projective S (PrincipalParts k S n)]
    {M : ModuleCat.{u} (differentialOperators k R)}
    {A : ModuleCat.{u} (differentialOperators k S)} {a : A ⟶ (inverseImage k R S).obj M}
    (ha : (inverseImage k S T).map a = 0) (z : A) :
    jet (IsScalarTower.toAlgHom R S T) 1 (toTensor M (a.hom z)) = 0 := by
  have h : (1 : T) ⊗ₜ[S] a.hom z = 0 :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ha) ((1 : T) ⊗ₜ[S] z)
  have h' := congrArg (inverseImageCancel (A := T) M) h
  rw [map_zero, inverseImageCancel_tmul] at h'
  refine Eq.trans ?_ h'
  induction toTensor M (a.hom z) using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
  | tmul s m =>
    simp [Algebra.smul_def]

variable [∀ n, Module.Finite S (PrincipalParts R S n)]
  [∀ n, Module.Projective S (PrincipalParts R S n)] {J : Type*} {T : J → Type*}
  [∀ j, CommRing (T j)] [∀ j, Algebra R (T j)] [∀ j, Module.Flat R (T j)]
  [∀ j, IsNoetherianRing (T j ⊗[R] S)]

/-- **A map to an inverse image that is zero along maps of algebras is zero.** -/
theorem eq_zero_of_forall_value [IsNoetherianRing R] [Module.Flat R S]
    (e : ∀ j, S →ₐ[R] T j) {I : Ideal R} (hI : (I.map (algebraMap R S)).IsRadical)
    (he : ∀ q ∈ (I.map (algebraMap R S)).minimalPrimes, ∃ j, q.map (e j) ≠ ⊤)
    {M : ModuleCat.{u} (differentialOperators k R)}
    (hM : ∀ c : M, ∃ n : ℕ, ∀ a ∈ I ^ n, a • c = 0) {ι : Type*}
    (ψ : Submodule.torsionBySet R M I →ₗ[R] ι →₀ R ⧸ I) (hψ : Function.Injective ψ)
    {A : ModuleCat.{u} (differentialOperators k S)} (a : A ⟶ (inverseImage k R S).obj M)
    (ha : ∀ j z, jet (e j) 1 (toTensor M (a.hom z)) = 0) : a = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun z => eq_zero_of_forall_jet_eq_zero e hI he hM ψ hψ
    fun j P => by
      have h := ha j (restrictOperatorScalars (k := k) P • z)
      rw [map_smul] at h
      have h' := toTensor_restrictOperatorScalars_smul M P (a.hom z)
      refine Eq.trans ?_ ((congrArg (jet (e j) 1) h').symm.trans h)
      change jet (e j) P (toTensor M (a.hom z)) = _
      generalize toTensor M (a.hom z) = x
      exact LinearMap.rTensor_comp_apply M (e j).toLinearMap (P : Module.End R S) x)

end DerivedGeometry.SmoothCrystals

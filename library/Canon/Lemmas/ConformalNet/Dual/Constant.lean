/-
Constant defects between trivial nets.
-/
import Canon.ConformalNet.Defect
import Canon.ConformalNet.Trivial
import Canon.Lemmas.ConformalNet.OrientedTensor
import Canon.Lemmas.ConformalNet.TensorDefect
import Canon.Lemmas.ConformalNet.UnitMap

/-!
# Constant defects between trivial nets

Any von Neumann algebra is a defect between trivial nets: on a positively oriented interval it is
the algebra, on a negatively oriented one its transpose.

## Main results

* `ConformalNet.BicolouredNet.exists_constant`: the defect, with identifications of its values with
the
  algebra that commute with all its maps.
-/

open VonNeumannAlgebra TomitaTakesaki

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- An algebra has, for each orientation, a copy with that orientation. -/
theorem exists_orientedCopy (M : VonNeumannAlgCat.{0}) :
    ∃ (N : Bool → VonNeumannAlgCat.{0}) (θ : ∀ b, M.Elements →ₗ[ℂ] (N b).Elements)
      (θ' : ∀ b, (N b).Elements →ₗ[ℂ] M.Elements),
      (∀ b, IsOrientedHom (b = true) (θ b)) ∧ (∀ b, IsOrientedHom (b = true) (θ' b)) ∧
        (∀ b x, θ' b (θ b x) = x) ∧ ∀ b x, θ b (θ' b x) = x := by
  refine (exists_conjugation M.space).elim fun j hj => ?_
  let Mt : VonNeumannAlgCat.{0} :=
    { space := M.space
      alg := generated (transpose j '' (M.alg : Set (M.space →L[ℂ] M.space))) }
  let τ : M.Elements →ₗ[ℂ] Mt.Elements :=
    { toFun := fun x => ⟨transpose j x.1, subset_generated _ ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (map_add (transpose j) x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul (transpose j) c x.1) }
  let τ' : Mt.Elements →ₗ[ℂ] M.Elements :=
    { toFun := fun x => ⟨transpose j x.1, transpose_mem_of_mem_generated hj x.2⟩
      map_add' := fun x y => Subtype.ext (map_add (transpose j) x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul (transpose j) c x.1) }
  have hτ : IsOrientedHom (false = true) τ :=
    ⟨Subtype.ext (transpose_one hj), fun x => Subtype.ext (transpose_star hj x.1),
      fun h => absurd h Bool.false_ne_true, fun _ x y => Subtype.ext (transpose_mul hj x.1 y.1),
      isNormalMap_transpose hj _⟩
  have hτ' : IsOrientedHom (false = true) τ' :=
    ⟨Subtype.ext (transpose_one hj), fun x => Subtype.ext (transpose_star hj x.1),
      fun h => absurd h Bool.false_ne_true, fun _ x y => Subtype.ext (transpose_mul hj x.1 y.1),
      isNormalMap_transpose hj _⟩
  have hid : IsOrientedHom (true = true) (LinearMap.id : M.Elements →ₗ[ℂ] M.Elements) :=
    ⟨rfl, fun _ => rfl, fun _ _ _ => rfl, fun h => absurd rfl h,
      (NormalStarAlgHom.id _).isNormal⟩
  exact ⟨fun b => match b with | true => M | false => Mt,
    fun b => match b with | true => LinearMap.id | false => τ,
    fun b => match b with | true => LinearMap.id | false => τ',
    fun b => match b with | true => hid | false => hτ,
    fun b => match b with | true => hid | false => hτ',
    fun b x => match b with
      | true => rfl
      | false => Subtype.ext (transpose_transpose hj x.1),
    fun b x => match b with
      | true => rfl
      | false => Subtype.ext (transpose_transpose hj x.1)⟩

namespace BicolouredNet

/-- **The constant defect of an algebra between trivial nets.** -/
theorem exists_constant (M : VonNeumannAlgCat.{0}) :
    ∃ (G : BicolouredNet Net.trivial Net.trivial) (θ : ∀ I, M.Elements →ₗ[ℂ] (G.alg I).Elements)
      (θ' : ∀ I, (G.alg I).Elements →ₗ[ℂ] M.Elements),
      (∀ I, IsOrientedHom (I.positive = true) (θ I)) ∧
        (∀ I, IsOrientedHom (I.positive = true) (θ' I)) ∧
        (∀ I x, θ' I (θ I x) = x) ∧ (∀ I x, θ I (θ' I x) = x) ∧
        ∀ {I J : BiInterval} (f : BiInterval.Emb I J) x, G.map f (θ I x) = θ J x := by
  refine (exists_orientedCopy M).elim fun N h => ?_
  refine h.elim fun θ h => ?_
  refine h.elim fun θ' h => ?_
  obtain ⟨hθ, hθ', h₁, h₂⟩ := h
  have hunit : ∀ b (z : scalarAlgebra.Elements) b',
      θ b' (θ' b (Exchange.unitMap (N b) z)) = Exchange.unitMap (N b') z := fun b z b' => by
    show θ b' (θ' b (Exchange.value z • 1)) = Exchange.value z • 1
    rw [map_smul, (hθ' b).map_one, map_smul, (hθ b').map_one]
  let G : BicolouredNet Net.trivial Net.trivial :=
    { alg := fun I => N I.positive
      map := fun {I J} _ => θ J.positive ∘ₗ θ' I.positive
      white := fun {_ I} _ => Exchange.unitMap (N I.positive)
      black := fun {_ I} _ => Exchange.unitMap (N I.positive)
      map_oriented := fun {I J} _ => (hθ J.positive).comp (hθ' I.positive) <| by
        show I.positive = J.positive ↔ _
        cases I.positive <;> cases J.positive <;> simp
      white_oriented := fun _ => ⟨Exchange.unitMap_one _, Exchange.unitMap_star _,
        fun _ => Exchange.unitMap_mul _, fun _ => Exchange.unitMap_mul_rev _,
        Exchange.isNormalMap_unitMap _⟩
      black_oriented := fun _ => ⟨Exchange.unitMap_one _, Exchange.unitMap_star _,
        fun _ => Exchange.unitMap_mul _, fun _ => Exchange.unitMap_mul_rev _,
        Exchange.isNormalMap_unitMap _⟩
      map_injective := fun {I J} _ x y h => by
        have h' := congrArg (θ' J.positive) h
        simp only [LinearMap.comp_apply, h₁] at h'
        have h'' := congrArg (θ I.positive) h'
        rwa [h₂, h₂] at h''
      map_id := fun I x => h₂ I.positive x
      map_comp := fun {I J K} _ _ x => by
        show _ = θ K.positive (θ' J.positive (θ J.positive (θ' I.positive x)))
        rw [h₁]
        rfl
      white_comp := fun _ _ _ => rfl
      black_comp := fun _ _ _ => rfl
      map_white := fun {_ I J} _ _ z => (hunit I.positive z J.positive).symm
      map_black := fun {_ I J} _ _ z => (hunit I.positive z J.positive).symm }
  refine ⟨G, fun I => θ I.positive, fun I => θ' I.positive, fun I => hθ _, fun I => hθ' _,
    fun I => h₁ _, fun I => h₂ _, fun {I J} _ x => ?_⟩
  show θ J.positive (θ' I.positive (θ I.positive x)) = _
  rw [h₁]

end BicolouredNet

end ConformalNet

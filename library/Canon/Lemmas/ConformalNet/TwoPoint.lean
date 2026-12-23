/-
The diagonal operators on the plane as a net, as a defect and as a sector.
-/
import Canon.ConformalNet.Sector
import Canon.Lemmas.ConformalNet.Coercions
import Canon.Lemmas.ConformalNet.ExchangeNet

/-!
# The diagonal operators on the plane

The diagonal operators on `ℂ²` form a constant net, a constant defect between trivial nets and a
sector of this defect. The exchange of the two entries twists each of them.

## Main definitions

* `ConformalNet.TwistedTwoPoint.twoPointNet`, `ConformalNet.TwistedTwoPoint.twistedWhite`: the net,
  and its identity defect with the maps of white intervals exchanged.
* `ConformalNet.LineTensor.twoPoint`, `ConformalNet.LineTensor.planeSector`: the defect and its
  sectors.

## Main results

* `ConformalNet.Net.map_scalar`: an oriented map of the scalars takes a scalar to the same scalar.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace Net

/-- An oriented map of the scalars takes a scalar to the same scalar. -/
theorem map_scalar {M : VonNeumannAlgCat.{0}} {p : Prop}
    {φ : scalarAlgebra.Elements →ₗ[ℂ] M.Elements} (h : IsOrientedHom p φ)
    (x : scalarAlgebra.Elements) : φ x = Exchange.unitMap M x := by
  show φ x = Exchange.value x • 1
  have hx : x = Exchange.value x • (1 : scalarAlgebra.Elements) :=
    ScalarBimodule.eq_smul_one x
  conv_lhs => rw [hx, map_smul, h.map_one]

end Net

namespace TwistedTwoPoint

/-- The diagonal operators on every interval with identity maps. -/
def twoPointNet : Net where
  alg _ := { space := Plane.Space, alg := Plane.diag }
  map _ := LinearMap.id
  map_one _ := rfl
  map_star _ _ := rfl
  map_mul _ _ _ _ := rfl
  map_mul_rev _ _ x y := Plane.diag_mul_comm x y
  map_normal _ := (NormalStarAlgHom.id Plane.diag).isNormal
  map_injective _ _ _ h := h
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- The identity defect of the two-point net with the white maps alone exchanged. -/
def twistedWhite : BicolouredNet twoPointNet twoPointNet where
  alg _ := { space := Plane.Space, alg := Plane.diag }
  map _ := LinearMap.id
  white _ := Plane.diagPower true
  black _ := LinearMap.id
  map_oriented _ := ⟨rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ x y => Plane.diag_mul_comm x y,
    (NormalStarAlgHom.id Plane.diag).isNormal⟩
  white_oriented _ := ⟨Plane.diagPower_one _, Plane.diagPower_star _,
    fun _ => Plane.diagPower_mul _,
    fun _ x y => (Plane.diagPower_mul _ x y).trans (Plane.diag_mul_comm _ _),
    Plane.isNormalMap_diagPower _⟩
  black_oriented _ := ⟨rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ x y => Plane.diag_mul_comm x y,
    (NormalStarAlgHom.id Plane.diag).isNormal⟩
  map_injective _ _ _ h := h
  map_id _ _ := rfl
  map_comp _ _ _ := rfl
  white_comp _ _ _ := rfl
  black_comp _ _ _ := rfl
  map_white _ _ _ := rfl
  map_black _ _ _ := rfl

/-- The exchange of the two entries as a normal homomorphism. -/
def exchange : NormalStarAlgHom Plane.diag Plane.diag where
  toStarAlgHom :=
    { toFun := Plane.diagPower true
      map_one' := Plane.diagPower_one true
      map_mul' := Plane.diagPower_mul true
      map_zero' := map_zero (Plane.diagPower true)
      map_add' := map_add (Plane.diagPower true)
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, Plane.diagPower_one]
      map_star' := Plane.diagPower_star true }
  isNormal := Plane.isNormalMap_diagPower true

/-- The exchange is an involution. -/
theorem exchange_exchange (x : Plane.diag.toStarSubalgebra) :
    exchange.toStarAlgHom (exchange.toStarAlgHom x) = x :=
  (Plane.diagPower_diagPower true true x).trans (Subtype.ext rfl)

end TwistedTwoPoint

namespace LineTensor

open VonNeumannAlgebra.ScalarBimodule

/-- The identity defect of the trivial net. -/
abbrev line : BicolouredNet Net.trivial Net.trivial := BicolouredNet.identity Net.trivial

/-- The constant defect `ℂ²` between trivial nets. -/
def twoPoint : BicolouredNet Net.trivial Net.trivial where
  alg _ := Exchange.alg
  map _ := LinearMap.id
  white _ := Exchange.unitMap Exchange.alg
  black _ := Exchange.unitMap Exchange.alg
  map_oriented _ := ⟨rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ x y => Plane.diag_mul_comm x y,
    (NormalStarAlgHom.id Exchange.alg.alg).isNormal⟩
  white_oriented _ := ⟨Exchange.unitMap_one _, Exchange.unitMap_star _,
    fun _ => Exchange.unitMap_mul _, fun _ => Exchange.unitMap_mul_rev _,
    Exchange.isNormalMap_unitMap _⟩
  black_oriented _ := ⟨Exchange.unitMap_one _, Exchange.unitMap_star _,
    fun _ => Exchange.unitMap_mul _, fun _ => Exchange.unitMap_mul_rev _,
    Exchange.isNormalMap_unitMap _⟩
  map_injective _ _ _ h := h
  map_id _ _ := rfl
  map_comp _ _ _ := rfl
  white_comp _ _ _ := rfl
  black_comp _ _ _ := rfl
  map_white _ _ _ := rfl
  map_black _ _ _ := rfl

/-- The diagonal operators acting on `ℂ²`, through the exchange of the entries when `b` is set. -/
def plane : Bool → (Exchange.alg.Elements →⋆ₐ[ℂ] (Plane.Space →L[ℂ] Plane.Space))
  | false => Exchange.alg.alg.toStarSubalgebra.subtype
  | true => Exchange.alg.alg.toStarSubalgebra.subtype.comp TwistedTwoPoint.exchange.toStarAlgHom

/-- The two actions are normal. -/
theorem isNormalMap_plane : ∀ b, IsNormalMap fun x => plane b x
  | false => (NormalStarAlgHom.id Exchange.alg.alg).isNormal
  | true => isNormalMap_comp (M := Exchange.alg) (N := Exchange.alg)
      (φ := fun x => Plane.diagPower true x) (π := fun z => Exchange.alg.alg.toStarSubalgebra.subtype z)
      (Plane.isNormalMap_diagPower true) (NormalStarAlgHom.id Exchange.alg.alg).isNormal

/-- They commute. -/
theorem plane_comm : ∀ a b x y, plane a x * plane b y = plane b y * plane a x
  | false, false, x, y => congrArg Subtype.val (Plane.diag_mul_comm x y)
  | false, true, x, y => congrArg Subtype.val (Plane.diag_mul_comm x (Plane.diagPower true y))
  | true, false, x, y => congrArg Subtype.val (Plane.diag_mul_comm (Plane.diagPower true x) y)
  | true, true, x, y =>
    congrArg Subtype.val (Plane.diag_mul_comm (Plane.diagPower true x) (Plane.diagPower true y))

/-- A representation sends scalars to scalars. -/
theorem apply_unitMap {M : VonNeumannAlgCat.{0}} {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (π : M.Elements →⋆ₐ[ℂ] (E →L[ℂ] E))
    (x : scalarAlgebra.Elements) : π (Exchange.unitMap M x) = act E x := by
  show π (Exchange.value x • (1 : M.Elements)) = Exchange.value x • (1 : E →L[ℂ] E)
  rw [map_smul, map_one]

/-- Scalar operators commute with every operator. -/
theorem act_comm_all {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (x : scalarAlgebra.Elements) (T : E →L[ℂ] E) : act E x * T = T * act E x := by
  show (Exchange.value x • (1 : E →L[ℂ] E)) * T = T * (Exchange.value x • (1 : E →L[ℂ] E))
  rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

/-- `ℂ²` as a sector of `twoPoint`, with either half read through the exchange or not. -/
def planeSector (upper lower : Bool) : Sector twoPoint twoPoint where
  space := Plane.Space
  white _ _ := act Plane.Space
  black _ _ := act Plane.Space
  upper _ _ := plane upper
  lower _ _ := plane lower
  white_normal _ _ := isNormalMap_act _
  black_normal _ _ := isNormalMap_act _
  upper_normal _ _ := isNormalMap_plane upper
  lower_normal _ _ := isNormalMap_plane lower
  white_incl _ _ _ _ _ := rfl
  black_incl _ _ _ _ _ := rfl
  upper_incl _ _ _ _ _ := rfl
  lower_incl _ _ _ _ _ := rfl
  upper_white _ _ _ x := apply_unitMap (plane upper) x
  upper_black _ _ _ x := apply_unitMap (plane upper) x
  lower_white _ _ _ x := apply_unitMap (plane lower) x
  lower_black _ _ _ x := apply_unitMap (plane lower) x
  white_white_comm _ _ _ x _ := act_comm_all x _
  black_black_comm _ _ _ x _ := act_comm_all x _
  white_black_comm _ _ x _ := act_comm_all x _
  white_upper_comm _ _ _ x _ := act_comm_all x _
  black_upper_comm _ _ _ x _ := act_comm_all x _
  white_lower_comm _ _ _ x _ := act_comm_all x _
  black_lower_comm _ _ _ x _ := act_comm_all x _
  upper_lower_comm _ _ _ _ x y := plane_comm upper lower x y

end LineTensor

end ConformalNet

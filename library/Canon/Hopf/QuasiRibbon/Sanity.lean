/-
Tests for `Hopf.quasiDrinfeldElement` and `Hopf.IsQuasiRibbonElement`.
-/
import Canon.Hopf.QuasiRibbon
import Canon.Lemmas.Hopf.QuasiDrinfeld
import Canon.Hopf.QuasiBialgebra.Sanity
import Canon.Hopf.Ribbon.Sanity
import Mathlib.Data.Complex.Basic

namespace Hopf

open TensorProduct HopfAlgebra

universe u v

section General

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [Algebra k H]

/-- The Drinfel'd element on pure tensors `ϕ = x ⊗ y ⊗ z` and `R = a ⊗ b`: the formula
`S(y β S(z)) S(b) α a x`. -/
theorem quasiDrinfeldElement_tmul (S : H →ₗ[k] H) (α β x y z a b : H) :
    quasiDrinfeldElement S α β ((x ⊗ₜ[k] y) ⊗ₜ[k] z) (a ⊗ₜ[k] b) =
      S (y * β * S z) * (S b * α * a) * x := by
  simp [quasiDrinfeldElement]

/-- The Drinfel'd element is additive in the R-matrix: the sum over the terms of `R`. -/
theorem quasiDrinfeldElement_add_right (S : H →ₗ[k] H) (α β : H) (ϕ : (H ⊗[k] H) ⊗[k] H)
    (R R' : H ⊗[k] H) :
    quasiDrinfeldElement S α β ϕ (R + R') =
      quasiDrinfeldElement S α β ϕ R + quasiDrinfeldElement S α β ϕ R' := by
  have h : ∀ t : H ⊗[k] H, ∀ c c' : H, mulInsertTwo S (c + c') LinearMap.id t =
      mulInsertTwo S c LinearMap.id t + mulInsertTwo S c' LinearMap.id t := by
    intro t c c'
    induction t with
    | zero => simp
    | tmul p q => simp [mul_add, add_mul]
    | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]; abel
  simp [quasiDrinfeldElement, h]

/-- The Drinfel'd element is additive in `ϕ`: the sum over the terms of `ϕ`. -/
theorem quasiDrinfeldElement_add_left (S : H →ₗ[k] H) (α β : H) (ϕ ϕ' : (H ⊗[k] H) ⊗[k] H)
    (R : H ⊗[k] H) :
    quasiDrinfeldElement S α β (ϕ + ϕ') R =
      quasiDrinfeldElement S α β ϕ R + quasiDrinfeldElement S α β ϕ' R := by
  simp [quasiDrinfeldElement]

end General

section Hopf

variable {k : Type u} {A : Type v} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- In a Hopf algebra, where the associator is `1` and `α = β = 1`, the Drinfel'd element is
Drinfel'd's `u = ∑ S(r²) r¹`. -/
theorem quasiDrinfeldElement_antipode (R : A ⊗[k] A) :
    quasiDrinfeldElement (antipode k) 1 1 1 R = drinfeldElement k R :=
  drinfeld_antipode_one R

/-- For a universal R-matrix of a Hopf algebra, with `R⁻¹` its inverse, the ribbon elements in
the sense of quasi-Hopf algebras are the ribbon elements of the ribbon Hopf algebra. -/
theorem isQuasiRibbonElement_iff_isRibbonElement {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R)
    (v : A) :
    IsQuasiRibbonElement Coalgebra.comul Coalgebra.counit (antipode k) 1 1 1 R
      (Ring.inverse R) v ↔ IsRibbonElement k R v := by
  rw [isRibbonElement_iff_central]
  constructor
  · intro h
    refine ⟨hR, h.central, ?_, h.antipode_eq, h.counit_eq, ?_⟩
    · rw [← quasiDrinfeldElement_antipode]
      exact h.sq
    · rw [h.comul_eq, inverse_mul_comm_inverse hR.isUnit, ← tmul_self_central h.central,
        mul_assoc, Ring.inverse_mul_cancel _ hR.isUnit_comm_mul, mul_one]
  · rintro ⟨-, hc, hsq, hS, hε, hΔ⟩
    refine ⟨hc, ?_, hS, hε, ?_⟩
    · rw [quasiDrinfeldElement_antipode]
      exact hsq
    · rw [inverse_mul_comm_inverse hR.isUnit, ← hΔ, ← hR.comm_mul_mul_comul, ← mul_assoc,
        Ring.inverse_mul_cancel _ hR.isUnit_comm_mul, one_mul]

/-- In a quasi-triangular Hopf algebra the Drinfel'd element satisfies `S²(x) u = u x`, that
is, `S(ξ) u = u S⁻¹(ξ)` for `ξ = S(x)`. -/
theorem antipode_antipode_mul_quasiDrinfeldElement {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R)
    (x : A) :
    antipode k (antipode k x) * quasiDrinfeldElement (antipode k) 1 1 1 R =
      quasiDrinfeldElement (antipode k) 1 1 1 R * x := by
  rw [quasiDrinfeldElement_antipode]
  exact hR.antipode_antipode_mul_drinfeldElement x

/-- In a quasi-triangular Hopf algebra `u S(u)` is central. -/
theorem quasiDrinfeldElement_mul_antipode_central {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R)
    (x : A) :
    quasiDrinfeldElement (antipode k) 1 1 1 R *
        antipode k (quasiDrinfeldElement (antipode k) 1 1 1 R) * x =
      x * (quasiDrinfeldElement (antipode k) 1 1 1 R *
        antipode k (quasiDrinfeldElement (antipode k) 1 1 1 R)) := by
  rw [quasiDrinfeldElement_antipode]
  exact hR.drinfeldElement_mul_antipode_central x

end Hopf

section HopfExamples

variable {k : Type u} [CommRing k]

/-- Sweedler's four-dimensional Hopf algebra with its triangular structure `R_α`: the
Drinfel'd element is the group-like `g`. -/
theorem quasiDrinfeldElement_sweedler {h : k} (hh : 2 * h = 1) (a : k) :
    quasiDrinfeldElement (antipode k) 1 1 1 (Sweedler.rMatrix h a) = (Sweedler.g : Sweedler k) := by
  rw [quasiDrinfeldElement_antipode, Sweedler.drinfeldElement_rMatrix hh a]

/-- In Sweedler's Hopf algebra with `R_α` the unit is a ribbon element. -/
theorem isQuasiRibbonElement_sweedler_one {h : k} (hh : 2 * h = 1) (a : k) :
    IsQuasiRibbonElement Coalgebra.comul Coalgebra.counit (antipode k) 1 1 1
      (Sweedler.rMatrix h a) (Ring.inverse (Sweedler.rMatrix h a)) (1 : Sweedler k) :=
  (isQuasiRibbonElement_iff_isRibbonElement
    (Sweedler.isTriangular_rMatrix hh a).toIsUniversalRMatrix _).2
    (isRibbonElement_sweedler_one hh a)

/-- In Sweedler's Hopf algebra the group-like `g`, which satisfies `g² = u S(u)`, `S(g) = g`,
`ε(g) = 1` and the coproduct condition, is not a ribbon element: it is not central. -/
theorem not_isQuasiRibbonElement_sweedler_g [Nontrivial k] {h : k} (hh : 2 * h = 1) (a : k) :
    ¬ IsQuasiRibbonElement Coalgebra.comul Coalgebra.counit (antipode k) 1 1 1
      (Sweedler.rMatrix h a) (Ring.inverse (Sweedler.rMatrix h a)) (Sweedler.g : Sweedler k) :=
  fun hv => not_isRibbonElement_sweedler_g hh a ((isQuasiRibbonElement_iff_isRibbonElement
    (Sweedler.isTriangular_rMatrix hh a).toIsUniversalRMatrix _).1 hv)

variable [Invertible (2 : k)]

/-- The quantum double of the group of order two, on the group algebra of `ℤ/2 × ℤ/2` with
`R = ½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)`: the Drinfel'd element is `½ (1 + b + a - b a)`. -/
theorem quasiDrinfeldElement_toric :
    quasiDrinfeldElement (antipode k) 1 1 1
        (Bicharacter.rMatrix k (KleinFour.genA k) (KleinFour.genB k)) =
      (⅟2 : k) • (1 + KleinFour.genB k + KleinFour.genA k -
        KleinFour.genB k * KleinFour.genA k) := by
  rw [quasiDrinfeldElement_antipode, Bicharacter.drinfeldElement_rMatrix (KleinFour.genA k)
    (KleinFour.isGroupLikeElem_genB k) (KleinFour.genB_mul_self k)]

/-- The Drinfel'd element of the quantum double of the group of order two is a ribbon element,
and the unit is not one, the R-matrix not being triangular. -/
theorem isQuasiRibbonElement_toric [Nontrivial k] :
    IsQuasiRibbonElement Coalgebra.comul Coalgebra.counit (antipode k) 1 1 1
        (Bicharacter.rMatrix k (KleinFour.genA k) (KleinFour.genB k))
        (Ring.inverse (Bicharacter.rMatrix k (KleinFour.genA k) (KleinFour.genB k)))
        ((⅟2 : k) • (1 + KleinFour.genB k + KleinFour.genA k -
          KleinFour.genB k * KleinFour.genA k)) ∧
      ¬ IsQuasiRibbonElement Coalgebra.comul Coalgebra.counit (antipode k) 1 1 1
        (Bicharacter.rMatrix k (KleinFour.genA k) (KleinFour.genB k))
        (Ring.inverse (Bicharacter.rMatrix k (KleinFour.genA k) (KleinFour.genB k)))
        (1 : MonoidAlgebra k (ℤˣ × ℤˣ)) := by
  have hR := (isRibbonElement_toric (k := k)).toIsUniversalRMatrix
  exact ⟨(isQuasiRibbonElement_iff_isRibbonElement hR _).2 isRibbonElement_toric,
    fun h => not_isRibbonElement_toric_one ((isQuasiRibbonElement_iff_isRibbonElement hR _).1 h)⟩

end HopfExamples

section Fun

variable {k : Type u} [CommRing k] {M : Type v} [Fintype M] [DecidableEq M]

/-- On the algebra of functions on a finite set, with `S` the pullback along `σ` and tensors
given by their values, the Drinfel'd element has the values
`u(g) = ϕ(g, σ g, σ (σ g)) β(σ g) r(g, σ g) α(g)`. -/
theorem quasiDrinfeldElement_fun (σ : M → M) (α β : M → k) (ϕ : M → M → M → k)
    (r : M → M → k) (g : M) :
    quasiDrinfeldElement (FunAlg.pull k σ).toLinearMap α β (FunAlg.tensorThree ϕ)
      (FunAlg.tensorTwo r) g = ϕ g (σ g) (σ (σ g)) * β (σ g) * r g (σ g) * α g :=
  FunAlg.drinfeld_apply σ α β ϕ r g

/-- On the algebra of functions on a finite set `M`, with the coproduct of an operation `m`,
evaluation at `e` as counit and `S` the pullback along `σ`, the ribbon elements are the
functions `v` with `v(g)² = u(g) u(σ g)`, `v(σ g) = v(g)`, `v(e) = 1` and
`v(m a b) = r⁻¹(a, b) r⁻¹(b, a) v(a) v(b)`; the centrality is automatic. -/
theorem isQuasiRibbonElement_fun_iff (m : M → M → M) (e : M) (σ : M → M) (α β : M → k)
    (ϕ : M → M → M → k) (r rinv : M → M → k) (v : M → k) :
    IsQuasiRibbonElement (FunAlg.comul k m).toLinearMap (FunAlg.counit k e).toLinearMap
        (FunAlg.pull k σ).toLinearMap α β (FunAlg.tensorThree ϕ) (FunAlg.tensorTwo r)
        (FunAlg.tensorTwo rinv) v ↔
      (∀ g, v g * v g = ϕ g (σ g) (σ (σ g)) * β (σ g) * r g (σ g) * α g *
        (ϕ (σ g) (σ (σ g)) (σ (σ (σ g))) * β (σ (σ g)) * r (σ g) (σ (σ g)) * α (σ g))) ∧
      (∀ g, v (σ g) = v g) ∧ v e = 1 ∧
      ∀ a b, v (m a b) = rinv a b * rinv b a * (v a * v b) := by
  constructor
  · intro h
    refine ⟨fun g => ?_, fun g => congrFun h.antipode_eq g, h.counit_eq, fun a b => ?_⟩
    · have h1 := congrFun h.sq g
      rwa [Pi.mul_apply, Pi.mul_apply, AlgHom.toLinearMap_apply, FunAlg.pull_apply,
        quasiDrinfeldElement_fun, quasiDrinfeldElement_fun] at h1
    · have h1 := congrArg (FunAlg.evalTwo k a b) h.comul_eq
      rwa [AlgHom.toLinearMap_apply, FunAlg.evalTwo_comul, map_mul, map_mul, FunAlg.evalTwo_comm,
        FunAlg.evalTwo_tensorTwo, FunAlg.evalTwo_tensorTwo, FunAlg.evalTwo_tmul] at h1
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun x => mul_comm _ _, funext fun g => ?_, funext h2, h3,
      FunAlg.ext_evalTwo fun a b => ?_⟩
    · rw [Pi.mul_apply, Pi.mul_apply, AlgHom.toLinearMap_apply, FunAlg.pull_apply,
        quasiDrinfeldElement_fun, quasiDrinfeldElement_fun]
      exact h1 g
    · rw [AlgHom.toLinearMap_apply, FunAlg.evalTwo_comul, map_mul, map_mul, FunAlg.evalTwo_comm,
        FunAlg.evalTwo_tensorTwo, FunAlg.evalTwo_tensorTwo, FunAlg.evalTwo_tmul]
      exact h4 a b

end Fun

section Semion

variable {k : Type u} [CommRing k] [Nontrivial k]

/-- The two-fold tensor on the functions on the group `ℤˣ` of order two with the value `c` at
`(-1, -1)` and `1` elsewhere. -/
def signTensorTwo (c : k) : (ℤˣ → k) ⊗[k] (ℤˣ → k) :=
  FunAlg.tensorTwo fun a b : ℤˣ => if a = -1 ∧ b = -1 then c else 1

/-- The Drinfel'd element of the functions on the group of order two with the associator of
value `-1` at `(-1, -1, -1)`, the antipode `(id, α, 1)` with `α(-1) = -1` and the tensor with
value `c` at `(-1, -1)`: the function with `u(1) = 1` and `u(-1) = c`. -/
theorem quasiDrinfeldElement_sign (c : k) :
    quasiDrinfeldElement LinearMap.id (fun g : ℤˣ => if g = -1 then (-1 : k) else 1) 1
      (QuasiBialgebra.signQuasiBialgebra k).associator⁻¹.val (signTensorTwo c) =
      fun g : ℤˣ => if g = -1 then c else 1 := by
  funext g
  rw [FunAlg.id_eq_pull]
  change quasiDrinfeldElement (FunAlg.pull k id).toLinearMap _ _
    (FunAlg.tensorThree fun a b c : ℤˣ => (((FunAlg.signCocycle k a b c)⁻¹ : kˣ) : k))
    (FunAlg.tensorTwo fun a b : ℤˣ => if a = -1 ∧ b = -1 then c else 1) g = _
  rw [quasiDrinfeldElement_fun]
  rcases Int.units_eq_one_or g with rfl | rfl <;> simp [FunAlg.signCocycle]

variable {i : k}

omit [Nontrivial k] in
/-- The tensor with value `i` at `(-1, -1)`, for `i² = -1`, is invertible: its inverse has the
value `-i` there. -/
theorem signTensorTwo_mul_neg (hi : i * i = -1) :
    signTensorTwo i * signTensorTwo (-i) = 1 ∧ signTensorTwo (-i) * signTensorTwo i = 1 := by
  constructor <;> refine FunAlg.ext_evalTwo fun a b => ?_ <;>
    rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;> simp [signTensorTwo, hi]

/-- The tensor with value `c` at `(-1, -1)` intertwines the coproduct and its opposite. -/
theorem comm_comul_mul_signTensorTwo (c : k) (f : ℤˣ → k) :
    TensorProduct.comm k (ℤˣ → k) (ℤˣ → k) ((QuasiBialgebra.signQuasiBialgebra k).comul f) *
        signTensorTwo c =
      signTensorTwo c * (QuasiBialgebra.signQuasiBialgebra k).comul f := by
  refine FunAlg.ext_evalTwo fun a b => ?_
  change FunAlg.evalTwo k a b (TensorProduct.comm k (ℤˣ → k) (ℤˣ → k)
    (FunAlg.comul k (· * ·) f) * signTensorTwo c) =
    FunAlg.evalTwo k a b (signTensorTwo c * FunAlg.comul k (· * ·) f)
  rw [map_mul, map_mul, FunAlg.evalTwo_comm, FunAlg.evalTwo_comul, FunAlg.evalTwo_comul,
    mul_comm a b, mul_comm]

/-- The hexagon identities `(id ⊗ Δ)(R) = φ⁻¹₂₃₁ R₁₃ φ₂₁₃ R₁₂ φ⁻¹` and
`(Δ ⊗ id)(R) = φ₃₁₂ R₁₃ φ⁻¹₁₃₂ R₂₃ φ` for the tensor `R` with value `i` at `(-1, -1)`, where
`i² = -1`, and the associator `φ` with value `-1` at `(-1, -1, -1)`, read at each triple of
points. -/
theorem signTensorTwo_hexagon (hi : i * i = -1) (a b c : ℤˣ) :
    FunAlg.evalTwo k a (b * c) (signTensorTwo i) =
        FunAlg.evalThree k b c a (QuasiBialgebra.signQuasiBialgebra k).associator⁻¹.val *
          FunAlg.evalTwo k a c (signTensorTwo i) *
          FunAlg.evalThree k b a c (QuasiBialgebra.signQuasiBialgebra k).associator.val *
          FunAlg.evalTwo k a b (signTensorTwo i) *
          FunAlg.evalThree k a b c (QuasiBialgebra.signQuasiBialgebra k).associator⁻¹.val ∧
      FunAlg.evalTwo k (a * b) c (signTensorTwo i) =
        FunAlg.evalThree k c a b (QuasiBialgebra.signQuasiBialgebra k).associator.val *
          FunAlg.evalTwo k a c (signTensorTwo i) *
          FunAlg.evalThree k a c b (QuasiBialgebra.signQuasiBialgebra k).associator⁻¹.val *
          FunAlg.evalTwo k b c (signTensorTwo i) *
          FunAlg.evalThree k a b c (QuasiBialgebra.signQuasiBialgebra k).associator.val := by
  rw [show (QuasiBialgebra.signQuasiBialgebra k).associator =
    FunAlg.unitThree (FunAlg.signCocycle k) from rfl]
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases Int.units_eq_one_or c with rfl | rfl <;>
    simp [signTensorTwo, FunAlg.signCocycle, hi]

/-- The ribbon elements of the functions on the group of order two with the associator of
value `-1` at `(-1, -1, -1)`, the antipode `(id, α, 1)` with `α(-1) = -1` and the R-matrix
with value `i` at `(-1, -1)`, where `i² = -1`: the functions `v` with `v(1) = 1` and
`v(-1)² = -1`. -/
theorem isQuasiRibbonElement_sign_iff (hi : i * i = -1) (v : ℤˣ → k) :
    IsQuasiRibbonElement (QuasiBialgebra.signQuasiBialgebra k).comul.toLinearMap
        (QuasiBialgebra.signQuasiBialgebra k).counit.toLinearMap LinearMap.id
        (fun g : ℤˣ => if g = -1 then (-1 : k) else 1) 1
        (QuasiBialgebra.signQuasiBialgebra k).associator⁻¹.val (signTensorTwo i)
        (signTensorTwo (-i)) v ↔ v 1 = 1 ∧ v (-1) * v (-1) = -1 := by
  rw [FunAlg.id_eq_pull]
  change IsQuasiRibbonElement (FunAlg.comul k (· * ·)).toLinearMap
    (FunAlg.counit k 1).toLinearMap (FunAlg.pull k id).toLinearMap _ _
    (FunAlg.tensorThree fun a b c : ℤˣ => (((FunAlg.signCocycle k a b c)⁻¹ : kˣ) : k))
    (FunAlg.tensorTwo fun a b : ℤˣ => if a = -1 ∧ b = -1 then i else 1)
    (FunAlg.tensorTwo fun a b : ℤˣ => if a = -1 ∧ b = -1 then -i else 1) v ↔ _
  rw [isQuasiRibbonElement_fun_iff]
  constructor
  · rintro ⟨h1, -, h3, -⟩
    refine ⟨h3, ?_⟩
    have := h1 (-1)
    simp [FunAlg.signCocycle] at this
    rw [this, hi]
  · rintro ⟨h1, h2⟩
    refine ⟨fun g => ?_, fun g => rfl, h1, fun a b => ?_⟩
    · rcases Int.units_eq_one_or g with rfl | rfl <;> simp [FunAlg.signCocycle, h1, h2, hi]
    · rcases Int.units_eq_one_or a with rfl | rfl <;>
        rcases Int.units_eq_one_or b with rfl | rfl <;> simp [h1, h2, hi]

/-- The Drinfel'd element `u`, with `u(1) = 1` and `u(-1) = i`, is a ribbon element of this
quasi-Hopf algebra, and so is the function with the values `1` and `-i`. -/
theorem isQuasiRibbonElement_sign (hi : i * i = -1) :
    IsQuasiRibbonElement (QuasiBialgebra.signQuasiBialgebra k).comul.toLinearMap
        (QuasiBialgebra.signQuasiBialgebra k).counit.toLinearMap LinearMap.id
        (fun g : ℤˣ => if g = -1 then (-1 : k) else 1) 1
        (QuasiBialgebra.signQuasiBialgebra k).associator⁻¹.val (signTensorTwo i)
        (signTensorTwo (-i)) (fun g : ℤˣ => if g = -1 then i else 1) ∧
      IsQuasiRibbonElement (QuasiBialgebra.signQuasiBialgebra k).comul.toLinearMap
        (QuasiBialgebra.signQuasiBialgebra k).counit.toLinearMap LinearMap.id
        (fun g : ℤˣ => if g = -1 then (-1 : k) else 1) 1
        (QuasiBialgebra.signQuasiBialgebra k).associator⁻¹.val (signTensorTwo i)
        (signTensorTwo (-i)) (fun g : ℤˣ => if g = -1 then -i else 1) :=
  ⟨(isQuasiRibbonElement_sign_iff hi _).2 (by simp [hi]),
    (isQuasiRibbonElement_sign_iff hi _).2 (by simp [hi])⟩

/-- The unit is not a ribbon element of this quasi-Hopf algebra when `2 ≠ 0` in `k`: its
square is not `u S(u)`. -/
theorem not_isQuasiRibbonElement_sign_one (hi : i * i = -1) (h2 : (2 : k) ≠ 0) :
    ¬ IsQuasiRibbonElement (QuasiBialgebra.signQuasiBialgebra k).comul.toLinearMap
        (QuasiBialgebra.signQuasiBialgebra k).counit.toLinearMap LinearMap.id
        (fun g : ℤˣ => if g = -1 then (-1 : k) else 1) 1
        (QuasiBialgebra.signQuasiBialgebra k).associator⁻¹.val (signTensorTwo i)
        (signTensorTwo (-i)) 1 := by
  rw [isQuasiRibbonElement_sign_iff hi]
  rintro ⟨-, h⟩
  apply h2
  simp only [Pi.one_apply, mul_one] at h
  linear_combination h

/-- Over the complex numbers, with `i` the imaginary unit: the Drinfel'd element of the
semion quasi-Hopf algebra, with the values `1` and `i`, is a ribbon element. -/
theorem isQuasiRibbonElement_sign_complex :
    IsQuasiRibbonElement (QuasiBialgebra.signQuasiBialgebra ℂ).comul.toLinearMap
        (QuasiBialgebra.signQuasiBialgebra ℂ).counit.toLinearMap LinearMap.id
        (fun g : ℤˣ => if g = -1 then (-1 : ℂ) else 1) 1
        (QuasiBialgebra.signQuasiBialgebra ℂ).associator⁻¹.val (signTensorTwo Complex.I)
        (signTensorTwo (-Complex.I))
        (quasiDrinfeldElement LinearMap.id (fun g : ℤˣ => if g = -1 then (-1 : ℂ) else 1) 1
          (QuasiBialgebra.signQuasiBialgebra ℂ).associator⁻¹.val (signTensorTwo Complex.I)) := by
  rw [quasiDrinfeldElement_sign]
  exact (isQuasiRibbonElement_sign Complex.I_mul_I).1

end Semion

end Hopf

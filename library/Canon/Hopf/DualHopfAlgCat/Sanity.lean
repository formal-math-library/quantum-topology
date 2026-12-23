/-
Tests for the dual Hopf algebra as an object of the category of Hopf algebras.
-/
import Canon.Hopf.DualHopfAlgCat
import Canon.Lemmas.Hopf.Dual
import Canon.Lemmas.Hopf.DualIntegral
import Canon.Lemmas.Hopf.Sweedler
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Bialgebra.Equiv
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for the dual Hopf algebra

* The underlying type of `Hopf.dualHopfAlgebra R H` is the type `Hopf.Dual R H` of linear forms
  on `H`, and its product, unit, coproduct, counit and antipode are the transposes of the
  coproduct, counit, product, unit and antipode of `H`; the formulas determine them.
* The dual of the group algebra of a finite group is the Hopf algebra of functions on the
  group: pointwise product, `Δ f (x, y) = f (x * y)`, `ε f = f 1` and `(S f) x = f x⁻¹`. It is
  commutative, so the dual of the rational group algebra of the symmetric group on three
  letters is not isomorphic to that group algebra.
* The dual of Sweedler's Hopf algebra is not commutative, and its antipode is not an
  involution. Values of its product, of its coproduct and of its antipode on coordinate forms
  tell it from its opposite and from its co-opposite, which are Hopf algebras too, with the
  inverse antipode.
* The dual has the dimension of `H`, it is involutory exactly when `H` is, and the dual of the
  dual is `H` as a bialgebra, through evaluation. For a group algebra, the evaluations at the
  elements of the group multiply as the group does and are group-like in the dual of the dual:
  the dual of the Hopf algebra of functions on a finite group is the group algebra.
-/

namespace Hopf

open TensorProduct

section Structure

variable {R H : Type*} [CommRing R] [Semiring H] [HopfAlgebra R H] [Module.Free R H]
  [Module.Finite R H]

/-- Link. The underlying type of the dual Hopf algebra is the type `Hopf.Dual R H` of the linear
forms on `H`. -/
theorem coe_dualHopfAlgebra : (dualHopfAlgebra R H : Type _) = Dual R H := rfl

/-- Value (product). If `Δ x = ∑ aᵢ ⊗ bᵢ` in `H`, then `(f * g) x = ∑ f aᵢ * g bᵢ`: the product
of the dual is the transpose of the coproduct, the first factor on the first leg. -/
theorem dualHopfAlgebra_mul_apply {ι : Type*} (f g : dualHopfAlgebra R H) (x : H)
    (s : Finset ι) (a b : ι → H)
    (hx : Coalgebra.comul (R := R) x = ∑ i ∈ s, a i ⊗ₜ[R] b i) :
    Dual.linearEquiv R H (f * g) x =
      ∑ i ∈ s, Dual.linearEquiv R H f (a i) * Dual.linearEquiv R H g (b i) :=
  Dual.mul_apply f g s a b hx

/-- Value (unit). The unit of the dual is the counit of `H`. -/
theorem dualHopfAlgebra_one_apply (x : H) :
    Dual.linearEquiv R H (1 : dualHopfAlgebra R H) x = Coalgebra.counit (R := R) x := rfl

/-- Value (coproduct). The coproduct of the dual is the transpose of the product of `H`:
`⟨Δ f, x ⊗ y⟩ = f (x * y)`. -/
theorem dualHopfAlgebra_comul_apply (f : dualHopfAlgebra R H) (x y : H) :
    Dual.dualDistrib R H (Coalgebra.comul (R := R) (A := dualHopfAlgebra R H) f) (x ⊗ₜ y) =
      Dual.linearEquiv R H f (x * y) :=
  Dual.dualDistrib_comul_tmul R H f x y

/-- Property. The coproduct of `f` is the only tensor whose pairing with every `x ⊗ y` is
`f (x * y)`. -/
theorem dualHopfAlgebra_comul_eq_iff (f : dualHopfAlgebra R H)
    (t : dualHopfAlgebra R H ⊗[R] dualHopfAlgebra R H) :
    Coalgebra.comul (R := R) f = t ↔
      ∀ x y : H, Dual.dualDistrib R H t (x ⊗ₜ y) = Dual.linearEquiv R H f (x * y) :=
  Dual.comul_eq_iff R H f t

/-- Value (counit). The counit of the dual is evaluation at the unit of `H`. -/
theorem dualHopfAlgebra_counit_apply (f : dualHopfAlgebra R H) :
    Coalgebra.counit (R := R) f = Dual.linearEquiv R H f 1 := rfl

/-- Value (antipode). The antipode of the dual is the transpose of the antipode of `H`. -/
theorem dualHopfAlgebra_antipode_apply (f : dualHopfAlgebra R H) (x : H) :
    Dual.linearEquiv R H (HopfAlgebra.antipode R (A := dualHopfAlgebra R H) f) x =
      Dual.linearEquiv R H f (HopfAlgebra.antipode R x) := rfl

/-- Link. The coproduct, the counit and the antipode of the dual Hopf algebra are
`Hopf.Dual.comul`, `Hopf.Dual.counit` and `Hopf.Dual.antipode`. -/
theorem dualHopfAlgebra_structure :
    Coalgebra.comul (R := R) (A := dualHopfAlgebra R H) = Dual.comul R H ∧
      Coalgebra.counit (R := R) (A := dualHopfAlgebra R H) = Dual.counit R H ∧
      HopfAlgebra.antipode R (A := dualHopfAlgebra R H) = Dual.antipode R H :=
  ⟨rfl, rfl, rfl⟩

/-- Property. The dual of a cocommutative Hopf algebra is commutative. -/
theorem dualHopfAlgebra_mul_comm [Coalgebra.IsCocomm R H] (f g : dualHopfAlgebra R H) :
    f * g = g * f :=
  mul_comm (G := WithConv (H →ₗ[R] R)) f g

/-- Property. The dual of an involutory Hopf algebra is involutory, and conversely. -/
theorem isInvolutory_dualHopfAlgebra_iff :
    IsInvolutory R (dualHopfAlgebra R H) ↔ IsInvolutory R H := by
  refine ⟨fun h x => ?_, fun h => Dual.isInvolutory h⟩
  apply Module.eval_apply_injective R
  ext φ
  exact congrArg (fun f : Dual R H => f x) (h ((Dual.linearEquiv R H).symm φ))

/-- Property (biduality). The dual of the dual is `H` again, as a bialgebra and so as a Hopf
algebra: evaluation, which sends `x` to the form `f ↦ f x`, is an isomorphism of bialgebras from
`H` onto the dual of the dual. -/
theorem exists_bialgEquiv_dualHopfAlgebra_dualHopfAlgebra :
    ∃ e : H ≃ₐc[R] dualHopfAlgebra R (dualHopfAlgebra R H),
      ∀ (x : H) (f : dualHopfAlgebra R H),
        Dual.linearEquiv R (dualHopfAlgebra R H) (e x) f = Dual.linearEquiv R H f x := by
  let φ : H →ₗ[R] Dual R (Dual R H) :=
    { toFun := fun x => WithConv.toConv (Dual.eval R H x)
      map_add' := fun x y => congrArg WithConv.toConv (LinearMap.ext fun f => map_add f x y)
      map_smul' := fun c x => congrArg WithConv.toConv (LinearMap.ext fun f => map_smul f c x) }
  have hbij : Function.Bijective φ :=
    ⟨fun a b h => Dual.eval_injective R H (congrArg WithConv.ofConv h), fun ν => by
      obtain ⟨a, ha⟩ := Dual.exists_eq_eval R H ν.ofConv
      exact ⟨a, congrArg WithConv.toConv ha.symm⟩⟩
  let e : H ≃ₐ[R] Dual R (Dual R H) :=
    AlgEquiv.ofBijective (AlgHom.ofLinearMap φ (Dual.toConv_eval_one R H)
      fun x y => (Dual.toConv_eval_mul R H x y).symm) hbij
  -- pairing the image of `u` under evaluation with `f ⊗ g` is pairing `f ⊗ g` with `u`
  have hpair : ∀ (u : H ⊗[R] H) (f g : Dual R H),
      Dual.dualDistrib R (Dual R H) (TensorProduct.map φ φ u) (f ⊗ₜ g) =
        Dual.dualDistrib R H (f ⊗ₜ g) u := by
    intro u f g
    induction u with
    | zero => simp
    | tmul a b => rfl
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  -- so the coproduct of the evaluation at `x` is the image of the coproduct of `x`
  have hcomul : ∀ x : H, Dual.comul R (Dual R H) (φ x) =
      TensorProduct.map φ φ (Coalgebra.comul (R := R) x) := fun x =>
    (Dual.comul_eq_iff R (Dual R H) (φ x) _).2 fun f g =>
      (hpair _ f g).trans (Dual.mul_apply_eq_dualDistrib f g x).symm
  exact ⟨BialgEquiv.ofAlgEquiv e (AlgHom.ext fun x => rfl)
    (AlgHom.ext fun x => (hcomul x).symm), fun x f => rfl⟩

end Structure

section Field

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- Property. The dual of a finite-dimensional Hopf algebra over a field has the same
dimension. -/
theorem finrank_dualHopfAlgebra :
    Module.finrank k (dualHopfAlgebra k H) = Module.finrank k H :=
  (LinearEquiv.finrank_eq (Dual.linearEquiv k H)).trans Subspace.dual_finrank_eq

end Field

section GroupAlgebra

variable {R G : Type*} [CommRing R] [Group G] [Finite G]

/-- Example (functions on a finite group). In the dual of the group algebra `R[G]`, products
are computed pointwise on the elements of the group. -/
theorem dualHopfAlgebra_monoidAlgebra_mul_apply (f g : dualHopfAlgebra R (MonoidAlgebra R G))
    (x : G) :
    Dual.linearEquiv R (MonoidAlgebra R G) (f * g) (MonoidAlgebra.single x 1) =
      Dual.linearEquiv R (MonoidAlgebra R G) f (MonoidAlgebra.single x 1) *
        Dual.linearEquiv R (MonoidAlgebra R G) g (MonoidAlgebra.single x 1) := by
  rw [dualHopfAlgebra_mul_apply f g (MonoidAlgebra.single x 1) {()}
    (fun _ => MonoidAlgebra.single x 1) (fun _ => MonoidAlgebra.single x 1) (by simp)]
  simp

/-- Example (functions on a finite group). The unit of the dual of `R[G]` is the constant
function `1`. -/
theorem dualHopfAlgebra_monoidAlgebra_one_apply (x : G) :
    Dual.linearEquiv R (MonoidAlgebra R G) (1 : dualHopfAlgebra R (MonoidAlgebra R G))
      (MonoidAlgebra.single x 1) = 1 := by
  rw [dualHopfAlgebra_one_apply, MonoidAlgebra.counit_single]
  simp

/-- Example (functions on a finite group). The coproduct of the dual of `R[G]` is
`Δ f (x, y) = f (x * y)`. -/
theorem dualHopfAlgebra_monoidAlgebra_comul_apply (f : dualHopfAlgebra R (MonoidAlgebra R G))
    (x y : G) :
    Dual.dualDistrib R (MonoidAlgebra R G)
        (Coalgebra.comul (R := R) (A := dualHopfAlgebra R (MonoidAlgebra R G)) f)
        (MonoidAlgebra.single x 1 ⊗ₜ MonoidAlgebra.single y 1) =
      Dual.linearEquiv R (MonoidAlgebra R G) f (MonoidAlgebra.single (x * y) 1) := by
  rw [dualHopfAlgebra_comul_apply, MonoidAlgebra.single_mul_single, mul_one]

/-- Example (functions on a finite group). The counit of the dual of `R[G]` is evaluation at
the neutral element. -/
theorem dualHopfAlgebra_monoidAlgebra_counit_apply (f : dualHopfAlgebra R (MonoidAlgebra R G)) :
    Coalgebra.counit (R := R) f =
      Dual.linearEquiv R (MonoidAlgebra R G) f (MonoidAlgebra.single 1 1) := rfl

/-- Example (functions on a finite group). The antipode of the dual of `R[G]` is
`(S f) x = f x⁻¹`. -/
theorem dualHopfAlgebra_monoidAlgebra_antipode_apply
    (f : dualHopfAlgebra R (MonoidAlgebra R G)) (x : G) :
    Dual.linearEquiv R (MonoidAlgebra R G)
        (HopfAlgebra.antipode R (A := dualHopfAlgebra R (MonoidAlgebra R G)) f)
        (MonoidAlgebra.single x 1) =
      Dual.linearEquiv R (MonoidAlgebra R G) f (MonoidAlgebra.single x⁻¹ 1) := by
  rw [dualHopfAlgebra_antipode_apply, MonoidAlgebra.antipode_single]
  simp

/-- Example (functions on a finite group). The dual of a group algebra is commutative, even
if the group is not. -/
theorem dualHopfAlgebra_monoidAlgebra_mul_comm (f g : dualHopfAlgebra R (MonoidAlgebra R G)) :
    f * g = g * f := by
  refine (Dual.linearEquiv R (MonoidAlgebra R G)).injective
    ((MonoidAlgebra.basis G R).ext fun x => ?_)
  have h : MonoidAlgebra.basis G R x = MonoidAlgebra.single x 1 := by simp
  rw [h, dualHopfAlgebra_monoidAlgebra_mul_apply, dualHopfAlgebra_monoidAlgebra_mul_apply,
    mul_comm]

/-- Example (the dual of the functions on a finite group is the group algebra). In the dual of
the dual of `R[G]`, let `F x` be the evaluation at the element `x` of the group. Then
`F x * F y = F (x * y)`, `Δ (F x) = F x ⊗ F x` and `ε (F x) = 1`, as for the elements of the
group in the group algebra. -/
theorem dualHopfAlgebra_dualHopfAlgebra_monoidAlgebra
    (F : G → dualHopfAlgebra R (dualHopfAlgebra R (MonoidAlgebra R G)))
    (hF : ∀ (x : G) (f : dualHopfAlgebra R (MonoidAlgebra R G)),
      Dual.linearEquiv R (dualHopfAlgebra R (MonoidAlgebra R G)) (F x) f =
        Dual.linearEquiv R (MonoidAlgebra R G) f (MonoidAlgebra.single x 1)) (x y : G) :
    F x * F y = F (x * y) ∧ Coalgebra.comul (R := R) (F x) = F x ⊗ₜ[R] F x ∧
      Coalgebra.counit (R := R) (F x) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨e, he⟩ := exists_bialgEquiv_dualHopfAlgebra_dualHopfAlgebra (R := R)
      (H := MonoidAlgebra R G)
    have hFe : ∀ x, F x = e (MonoidAlgebra.single x 1) := fun x =>
      (Dual.linearEquiv R (dualHopfAlgebra R (MonoidAlgebra R G))).injective
        (LinearMap.ext fun f => (hF x f).trans (he _ f).symm)
    rw [hFe, hFe, hFe, ← map_mul, MonoidAlgebra.single_mul_single, mul_one]
  · refine (dualHopfAlgebra_comul_eq_iff (F x) (F x ⊗ₜ[R] F x)).2 fun f g => ?_
    rw [hF, dualHopfAlgebra_monoidAlgebra_mul_apply, ← hF x f, ← hF x g]
    rfl
  · rw [dualHopfAlgebra_counit_apply, hF, dualHopfAlgebra_monoidAlgebra_one_apply]

end GroupAlgebra

section NonExamples

/-- Non-example. The rational group algebra of the symmetric group on three letters is not
commutative and its dual is, so the dual Hopf algebra is not isomorphic, as an algebra, to the
group algebra itself. -/
theorem not_nonempty_dualHopfAlgebra_algEquiv_perm :
    ¬ Nonempty (dualHopfAlgebra ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) ≃ₐ[ℚ]
      MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) := by
  rintro ⟨e⟩
  have hcomm : ∀ a b : MonoidAlgebra ℚ (Equiv.Perm (Fin 3)), a * b = b * a := fun a b => by
    have h := congrArg e (dualHopfAlgebra_monoidAlgebra_mul_comm (e.symm a) (e.symm b))
    rwa [map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply] at h
  have h := hcomm (MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) 1)
    (MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) 1)
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_left_inj (by norm_num)] at h
  revert h
  decide

/-- Value. In the dual of Sweedler's four-dimensional Hopf algebra over the rational numbers,
let `f` be the coordinate form along `x` and `g` the coordinate form along `g`. The product
`f * g` takes the value `1` at `x`, and the product `g * f` takes the value `0` there:
`Δ x = x ⊗ g + 1 ⊗ x`, and the first factor of a product is evaluated on the first leg. -/
theorem dualHopfAlgebra_sweedler_mul_apply_x (f g : dualHopfAlgebra ℚ (Sweedler ℚ))
    (hf : Dual.linearEquiv ℚ (Sweedler ℚ) f = Sweedler.coeffXLin)
    (hg : Dual.linearEquiv ℚ (Sweedler ℚ) g = Sweedler.coeffGLin) :
    Dual.linearEquiv ℚ (Sweedler ℚ) (f * g) Sweedler.x = 1 ∧
      Dual.linearEquiv ℚ (Sweedler ℚ) (g * f) Sweedler.x = 0 := by
  have hx : Coalgebra.comul (R := ℚ) (Sweedler.x : Sweedler ℚ) =
      ∑ i, ![Sweedler.x, 1] i ⊗ₜ[ℚ] ![Sweedler.g, Sweedler.x] i := by
    simp [Fin.sum_univ_two]
  rw [dualHopfAlgebra_mul_apply f g _ Finset.univ _ _ hx,
    dualHopfAlgebra_mul_apply g f _ Finset.univ _ _ hx, hf, hg]
  simp [Fin.sum_univ_two]

/-- Value. In the dual of Sweedler's Hopf algebra over the rational numbers, let `f` be the
coordinate form along `g * x`. Its coproduct pairs with `g ⊗ x` to `f (g * x) = 1` and with
`x ⊗ g` to `f (x * g) = -1`: the first leg of the coproduct is evaluated on the left factor of a
product. -/
theorem dualHopfAlgebra_sweedler_comul_apply (f : dualHopfAlgebra ℚ (Sweedler ℚ))
    (hf : Dual.linearEquiv ℚ (Sweedler ℚ) f = Sweedler.coeffGXLin) :
    Dual.dualDistrib ℚ (Sweedler ℚ)
        (Coalgebra.comul (R := ℚ) (A := dualHopfAlgebra ℚ (Sweedler ℚ)) f)
        (Sweedler.g ⊗ₜ Sweedler.x) = 1 ∧
      Dual.dualDistrib ℚ (Sweedler ℚ)
        (Coalgebra.comul (R := ℚ) (A := dualHopfAlgebra ℚ (Sweedler ℚ)) f)
        (Sweedler.x ⊗ₜ Sweedler.g) = -1 := by
  rw [dualHopfAlgebra_comul_apply, dualHopfAlgebra_comul_apply, hf]
  simp [Sweedler.coeffGXLin]

/-- Value. In the dual of Sweedler's Hopf algebra over the rational numbers, let `f` be the
coordinate form along `g * x`. Its antipode takes the value `f (S x) = f (g * x) = 1` at `x`;
the transpose of the inverse of `S` would give `f (-(g * x)) = -1`. -/
theorem dualHopfAlgebra_sweedler_antipode_apply_x (f : dualHopfAlgebra ℚ (Sweedler ℚ))
    (hf : Dual.linearEquiv ℚ (Sweedler ℚ) f = Sweedler.coeffGXLin) :
    Dual.linearEquiv ℚ (Sweedler ℚ)
      (HopfAlgebra.antipode ℚ (A := dualHopfAlgebra ℚ (Sweedler ℚ)) f) Sweedler.x = 1 := by
  rw [dualHopfAlgebra_antipode_apply, hf]
  simp [Sweedler.coeffGXLin]

/-- Non-example. The dual of Sweedler's four-dimensional Hopf algebra over the rational numbers
is not commutative: the coordinate forms along `x` and along `g` do not commute, because
`Δ x = x ⊗ g + 1 ⊗ x`. -/
theorem dualHopfAlgebra_sweedler_not_comm :
    ∃ f g : dualHopfAlgebra ℚ (Sweedler ℚ), f * g ≠ g * f := by
  refine ⟨(Dual.linearEquiv ℚ (Sweedler ℚ)).symm Sweedler.coeffXLin,
    (Dual.linearEquiv ℚ (Sweedler ℚ)).symm Sweedler.coeffGLin, fun h => ?_⟩
  have h2 := congrArg (fun f : Dual ℚ (Sweedler ℚ) => f Sweedler.x) h
  have hx : Coalgebra.comul (R := ℚ) (Sweedler.x : Sweedler ℚ) =
      ∑ i, ![Sweedler.x, 1] i ⊗ₜ[ℚ] ![Sweedler.g, Sweedler.x] i := by
    simp [Fin.sum_univ_two]
  have h3 : ∀ f f' : Dual ℚ (Sweedler ℚ),
      (f * f') Sweedler.x = f Sweedler.x * f' Sweedler.g + f 1 * f' Sweedler.x := fun f f' => by
    rw [Dual.mul_apply f f' Finset.univ ![Sweedler.x, 1] ![Sweedler.g, Sweedler.x] hx]
    simp [Fin.sum_univ_two]
  change ((Dual.linearEquiv ℚ (Sweedler ℚ)).symm Sweedler.coeffXLin *
      (Dual.linearEquiv ℚ (Sweedler ℚ)).symm Sweedler.coeffGLin : Dual ℚ (Sweedler ℚ))
        Sweedler.x =
    ((Dual.linearEquiv ℚ (Sweedler ℚ)).symm Sweedler.coeffGLin *
      (Dual.linearEquiv ℚ (Sweedler ℚ)).symm Sweedler.coeffXLin : Dual ℚ (Sweedler ℚ))
        Sweedler.x at h2
  rw [h3, h3] at h2
  simp at h2

/-- Non-example. The dual of Sweedler's Hopf algebra over the rational numbers is not
involutory, as Sweedler's Hopf algebra itself is not. -/
theorem not_isInvolutory_dualHopfAlgebra_sweedler :
    ¬ IsInvolutory ℚ (dualHopfAlgebra ℚ (Sweedler ℚ)) := by
  rw [isInvolutory_dualHopfAlgebra_iff]
  intro h
  exact Sweedler.antipode_antipode_x_ne (R := ℚ) two_ne_zero (h Sweedler.x)

end NonExamples

end Hopf

import Canon.Geometry.Manifold.Symplectic.CoadjointOrbit
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open LieAlgebra

namespace CoadjointOrbitSanity

/-- `𝔰𝔬(3)` over `ℚ`, the space `ℚ³` with the cross product as Lie bracket. -/
def So3 : Type := Fin 3 → ℚ

instance : LieRing So3 := Cross.lieRing (R := ℚ)

instance : Module ℚ So3 := inferInstanceAs (Module ℚ (Fin 3 → ℚ))

instance : Module.Finite ℚ So3 := inferInstanceAs (Module.Finite ℚ (Fin 3 → ℚ))

instance : LieAlgebra ℚ So3 where
  lie_smul t x y := map_smul (crossProduct (R := ℚ) x) t y

/-- The standard basis vector `e₁`. -/
def e₁ : So3 := ![1, 0, 0]

/-- The standard basis vector `e₂`. -/
def e₂ : So3 := ![0, 1, 0]

/-- The standard basis vector `e₃`. -/
def e₃ : So3 := ![0, 0, 1]

/-- The coordinate functional `ξ₃ = e₃*`, `X ↦ X₃`. -/
def ξ₃ : Module.Dual ℚ So3 where
  toFun X := X 2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value of `ξ₃`. -/
theorem ξ₃_apply (X : So3) : ξ₃ X = X 2 := rfl

/-- The functional `id ∈ ℚ*`. -/
def idDual : Module.Dual ℚ ℚ := LinearMap.id

attribute [local instance] LieRing.ofAssociativeRing

/-- `ℚˣ` acting on the abelian Lie algebra `ℚ` by scaling (by Lie automorphisms). -/
def scaling : Representation ℚ ℚˣ ℚ where
  toFun t := (t : ℚ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' s t := by ext; simp [mul_comm]

/-- The unit `2 ∈ ℚˣ`. -/
def two : ℚˣ := Units.mk0 2 two_ne_zero

/-- In `𝔰𝔬(3)`, `e₃` lies in `𝔤_ξ` for `ξ = e₃*` but `e₁` does not: the stabilizer is the axis of
`ξ`, neither the kernel of `ξ` (which contains `e₁`, not `e₃`) nor the centre (which is `0`).
Catalogue: nt-def-coadjoint-action. -/
theorem coadjointLieStabilizer_so3 :
    e₃ ∈ coadjointLieStabilizer ξ₃ ∧ e₁ ∉ coadjointLieStabilizer ξ₃ := by
  constructor
  · show ⁅e₃, ξ₃⁆ = 0
    exact LinearMap.ext fun Y => show -(e₃ 0 * Y 1 - e₃ 1 * Y 0) = (0 : ℚ) by simp [e₃]
  · intro h
    have := LinearMap.congr_fun (show ⁅e₁, ξ₃⁆ = 0 from h) e₂
    change -(e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) = (0 : ℚ) at this
    simp [e₁, e₂] at this

/-- In `𝔰𝔬(3)`, the tangent space `𝔤/𝔤_ξ` to the coadjoint orbit of `ξ = e₃*` (a 2-sphere) has
dimension `2`.
Catalogue: nt-def-coadjoint-action. -/
theorem finrank_so3_quot :
    Module.finrank ℚ (So3 ⧸ (coadjointLieStabilizer ξ₃).toSubmodule) = 2 := by
  have he₃ : e₃ ≠ 0 := fun h => by
    have := congrArg ξ₃ h
    rw [map_zero, ξ₃_apply] at this
    simp [e₃] at this
  have hspan : (coadjointLieStabilizer ξ₃).toSubmodule = ℚ ∙ e₃ := by
    ext X
    rw [LieSubalgebra.mem_toSubmodule, Submodule.mem_span_singleton]
    constructor
    · intro h
      have h₁ : X 1 = 0 := by
        have := LinearMap.congr_fun (show ⁅X, ξ₃⁆ = 0 from h) e₁
        change -(X 0 * e₁ 1 - X 1 * e₁ 0) = (0 : ℚ) at this
        simpa [e₁] using this
      have h₂ : X 0 = 0 := by
        have := LinearMap.congr_fun (show ⁅X, ξ₃⁆ = 0 from h) e₂
        change -(X 0 * e₂ 1 - X 1 * e₂ 0) = (0 : ℚ) at this
        simpa [e₂] using this
      refine ⟨X 2, ?_⟩
      show X 2 • (![0, 0, 1] : Fin 3 → ℚ) = (X : Fin 3 → ℚ)
      funext i
      fin_cases i <;> simp [h₁, h₂]
    · rintro ⟨a, rfl⟩
      exact (coadjointLieStabilizer ξ₃).smul_mem a coadjointLieStabilizer_so3.1
  have h := Submodule.finrank_quotient_add_finrank (ℚ ∙ e₃)
  rw [finrank_span_singleton he₃] at h
  have h3 : Module.finrank ℚ So3 = 3 := Module.finrank_fin_fun (R := ℚ)
  rw [hspan]
  omega

/-- The coadjoint stabilizer of `0` is everything (`2 ∈ G_0`) while the stabilizer of `id ∈ ℚ*`
under scaling is trivial (`2 ∉ G_id`): `G_ξ` depends on `ξ`, it is not the kernel of the action.
Catalogue: nt-def-coadjoint-action. -/
theorem coadjointStabilizer_scaling :
    two ∈ coadjointStabilizer (R := ℚ) (L := ℚ) scaling 0 ∧
      two ∉ coadjointStabilizer (R := ℚ) (L := ℚ) scaling idDual := by
  constructor
  · show scaling.dual two 0 = 0
    exact map_zero _
  · intro h
    have := LinearMap.congr_fun
      (show scaling.dual two idDual = idDual from h) 1
    simp [scaling, two, idDual, Module.Dual.transpose_apply] at this

/-- The coadjoint orbit of `id ∈ ℚ*` under scaling contains `2 • id` (as `Ad*(t) ξ = t⁻¹ ξ`, with
`t = 1/2`) but not `0`: an orbit, not the cone or closure over it.
Catalogue: nt-def-coadjoint-action. -/
theorem coadjointOrbit_scaling :
    (2 : ℚ) • idDual ∈ coadjointOrbitOfRep (R := ℚ) (L := ℚ) scaling idDual ∧
      0 ∉ coadjointOrbitOfRep (R := ℚ) (L := ℚ) scaling idDual := by
  unfold coadjointOrbitOfRep
  constructor
  · refine ⟨Units.mk0 2⁻¹ (by norm_num), LinearMap.ext_ring ?_⟩
    simp [scaling, idDual, Module.Dual.transpose_apply]
  · rintro ⟨g, hg⟩
    have := LinearMap.congr_fun hg 1
    simp [scaling, idDual, Module.Dual.transpose_apply] at this

/-- `G_ξ` is Mathlib's stabilizer of `ξ` for the action `g • ξ = Ad*(g) ξ`
(`MulAction.compHom` along `Representation.dual`), by definition.
Catalogue: nt-def-coadjoint-action. -/
theorem coadjointStabilizer_eq_stabilizer {R G L : Type*} [CommRing R] [Group G] [LieRing L]
    [LieAlgebra R L] (Ad : Representation R G L) (ξ : Module.Dual R L) :
    letI := MulAction.compHom (Module.Dual R L) Ad.dual
    coadjointStabilizer Ad ξ = MulAction.stabilizer G ξ := by
  let := MulAction.compHom (Module.Dual R L) Ad.dual
  ext g
  rfl

/-- `O_ξ` is Mathlib's orbit of `ξ` for the action `g • ξ = Ad*(g) ξ`
(`MulAction.compHom` along `Representation.dual`), by definition.
Catalogue: nt-def-coadjoint-action. -/
theorem coadjointOrbitOfRep_eq_orbit {R G L : Type*} [CommRing R] [Group G] [LieRing L]
    [LieAlgebra R L] (Ad : Representation R G L) (ξ : Module.Dual R L) :
    letI := MulAction.compHom (Module.Dual R L) Ad.dual
    coadjointOrbitOfRep Ad ξ = MulAction.orbit G ξ := by
  let := MulAction.compHom (Module.Dual R L) Ad.dual
  rfl

/-- On `𝔰𝔬(3)`: `ω_ξ(e₁, e₂) = ξ(e₁ × e₂) = 1` for `ξ = e₃*` (sign test: `ξ⁅Y, X⁆` or
`(ad*(X) ξ)(Y)` would give `-1`).
Catalogue: nt-def-kirillov-kostant-souriau-form. -/
theorem kirillovForm_so3 : kirillovForm ξ₃ e₁ e₂ = 1 := by
  show e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 = (1 : ℚ)
  simp [e₁, e₂]

/-- `e₃ ∈ 𝔤_ξ` lies in the kernel of `ω_ξ` on `𝔰𝔬(3)`, `ξ = e₃*`.
Catalogue: nt-def-kirillov-kostant-souriau-form. -/
theorem kirillovForm_so3_e₃ : kirillovForm ξ₃ e₃ = 0 :=
  LinearMap.ext fun Y => show e₃ 0 * Y 1 - e₃ 1 * Y 0 = (0 : ℚ) by simp [e₃]

/-- The descended form on `𝔤/𝔤_ξ`: `ω̄_ξ(ē₁, ē₂) = 1` on `𝔰𝔬(3)`, `ξ = e₃*`.
Catalogue: nt-def-kirillov-kostant-souriau-form. -/
theorem kirillovFormQuot_so3 :
    kirillovFormQuot ξ₃ (Submodule.Quotient.mk e₁) (Submodule.Quotient.mk e₂) = 1 := by
  show e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 = (1 : ℚ)
  simp [e₁, e₂]

/-- Degenerate case: for `ξ = 0` the Kirillov form is `0`.
Catalogue: nt-def-kirillov-kostant-souriau-form. -/
theorem kirillovForm_zero {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] :
    kirillovForm (0 : Module.Dual R L) = 0 :=
  LinearMap.ext₂ fun _ _ => rfl

/-- Degenerate case: for `ξ = 0` the descended form on `𝔤/𝔤_0 = 0` is `0`.
Catalogue: nt-def-kirillov-kostant-souriau-form. -/
theorem kirillovFormQuot_zero {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] :
    kirillovFormQuot (0 : Module.Dual R L) = 0 :=
  Submodule.linearMap_qext _ <| LinearMap.ext fun _ =>
    Submodule.linearMap_qext _ <| LinearMap.ext fun _ => rfl

/-- The kernel of `ω_ξ` is exactly `𝔤_ξ`: `ω_ξ(X, ·) = 0 ↔ X ∈ 𝔤_ξ`.
Catalogue: nt-def-kirillov-kostant-souriau-form. -/
theorem kirillovForm_eq_zero_iff {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (ξ : Module.Dual R L) (X : L) :
    (∀ Y, kirillovForm ξ X Y = 0) ↔ X ∈ coadjointLieStabilizer ξ := by
  refine ⟨fun h => ?_, fun h Y => ?_⟩
  · show ⁅X, ξ⁆ = 0
    exact LinearMap.ext fun Y => by
      rw [Module.Dual.lie_apply, LinearMap.zero_apply, neg_eq_zero]
      exact h Y
  · have := LinearMap.congr_fun (show ⁅X, ξ⁆ = 0 from h) Y
    rwa [Module.Dual.lie_apply, LinearMap.zero_apply, neg_eq_zero] at this

/-- The descended Kirillov form `ω̄_ξ` is nondegenerate on `𝔤/𝔤_ξ`.
Catalogue: nt-def-kirillov-kostant-souriau-form. -/
theorem kirillovFormQuot_nondegenerate {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (ξ : Module.Dual R L) : (kirillovFormQuot ξ).Nondegenerate := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨X, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine (Submodule.Quotient.mk_eq_zero _).mpr ((kirillovForm_eq_zero_iff ξ X).mp fun Y => ?_)
    exact hx (Submodule.Quotient.mk Y)
  · obtain ⟨Y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine (Submodule.Quotient.mk_eq_zero _).mpr ((kirillovForm_eq_zero_iff ξ Y).mp fun X => ?_)
    have h : ξ ⁅X, Y⁆ = 0 := hy (Submodule.Quotient.mk X)
    show ξ ⁅Y, X⁆ = 0
    rw [← lie_skew, map_neg, h, neg_zero]

/-- `Perm.ModSumCongr (Fin 0) (Fin 2)` has a single element. -/
instance modSumCongr_subsingleton :
    Subsingleton
      (Quotient (QuotientGroup.leftRel (Equiv.Perm.sumCongrHom (Fin (2 * 0)) (Fin 2)).range)) := by
  have : IsEmpty (Fin (2 * 0)) := inferInstanceAs (IsEmpty (Fin 0))
  refine ⟨fun a b => Quotient.inductionOn₂' a b fun σ τ => QuotientGroup.eq.mpr ?_⟩
  generalize σ⁻¹ * τ = q
  refine MonoidHom.mem_range.mpr
    ⟨(1, (Equiv.emptySum (Fin (2 * 0)) (Fin 2)).permCongr q), Equiv.ext fun x => ?_⟩
  rcases x with x | x
  · exact isEmptyElim x
  · rcases h : q (Sum.inr x) with y | y
    · exact isEmptyElim y
    · simp [Equiv.permCongr_apply, h]

/-- The first wedge power of a 2-form is the form itself: `ω^1 = ω`.
Catalogue: nt-con-liouville-volume-form. -/
theorem wedgePow_one_apply {M : Type*} [AddCommGroup M] [Module ℚ M] (ω : M [⋀^Fin 2]→ₗ[ℚ] ℚ)
    (v : Fin (2 * 1) → M) : ω.wedgePow 1 v = ω (fun i => v (Fin.cast (by norm_num) i)) := by
  have hs : ∀ w : Fin (2 * 0) ⊕ Fin 2 → M,
      (∑ σ : Equiv.Perm.ModSumCongr (Fin (2 * 0)) (Fin 2),
        AlternatingMap.domCoprod.summand (ω.wedgePow 0) ω σ) w =
      AlternatingMap.domCoprod.summand (ω.wedgePow 0) ω (Quotient.mk'' 1) w := fun w =>
    DFunLike.congr_fun (Finset.sum_eq_single _
      (fun b _ hb => absurd (@Subsingleton.elim _ modSumCongr_subsingleton b _) hb)
      (fun h => absurd (Finset.mem_univ _) h)) w
  rw [AlternatingMap.wedgePow, AlternatingMap.domDomCongr_apply,
    LinearMap.compAlternatingMap_apply, AlternatingMap.domCoprod_apply]
  rw [hs, AlternatingMap.domCoprod.summand_mk'']
  simp [AlternatingMap.wedgePow, LinearMap.mul'_apply]
  all_goals first
    | rfl
    | (congr 1; funext i; fin_cases i <;> rfl)

/-- The pair `(ē₁, ē₂)` in `𝔤/𝔤_ξ`, `ξ = e₃*`. -/
def v₁₂ : Fin (2 * 1) → So3 ⧸ (coadjointLieStabilizer ξ₃).toSubmodule :=
  fun i => if i.val = 0 then Submodule.Quotient.mk e₁ else Submodule.Quotient.mk e₂

/-- On the 2-sphere orbit of `ξ = e₃*` in `𝔰𝔬(3)*`, the KKS 2-form and its first wedge power take
the value `1` on `(ē₁, ē₂)`.
Catalogue: nt-con-liouville-volume-form. -/
theorem wedgePow_kirillovTwoForm_so3 : (kirillovTwoForm ξ₃).wedgePow 1 v₁₂ = 1 := by
  rw [wedgePow_one_apply]
  show e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 = (1 : ℚ)
  simp [e₁, e₂]

/-- Degenerate case: for `ξ = 0` the orbit is a point (`𝔤_ξ = 𝔤`, `d = 0`) and the Liouville form
is the constant `1`.
Catalogue: nt-con-liouville-volume-form. -/
theorem liouvilleForm_zero : ∀ v, liouvilleForm (0 : Module.Dual ℚ So3) v = 1 := by
  have htop : (coadjointLieStabilizer (0 : Module.Dual ℚ So3)).toSubmodule = ⊤ :=
    eq_top_iff.mpr fun X _ => show ⁅X, (0 : Module.Dual ℚ So3)⁆ = 0 from lie_zero X
  have h0 : Module.finrank ℚ
      (So3 ⧸ (coadjointLieStabilizer (0 : Module.Dual ℚ So3)).toSubmodule) = 0 := by
    rw [htop]
    exact Module.finrank_zero_of_subsingleton
  unfold liouvilleForm
  rw [h0, Nat.zero_div]
  intro v
  rfl

/-- The Liouville form on the 2-sphere orbit of `ξ = e₃*` in `𝔰𝔬(3)*` is a nonzero top form.
Catalogue: nt-con-liouville-volume-form. -/
theorem liouvilleForm_so3_ne_zero : liouvilleForm ξ₃ ≠ 0 := by
  unfold liouvilleForm
  rw [finrank_so3_quot, show (2 : ℕ) / 2 = 1 from rfl]
  intro h
  have := DFunLike.congr_fun h v₁₂
  rw [wedgePow_kirillovTwoForm_so3, AlternatingMap.zero_apply] at this
  exact one_ne_zero this

/-- The standard form `e₁* ∧ f₁* + e₂* ∧ f₂*` on `ℚ⁴ = ⟨e₁, f₁, e₂, f₂⟩`. -/
def stdForm : (Fin 4 → ℚ) [⋀^Fin 2]→ₗ[ℚ] ℚ where
  toFun v := v 0 0 * v 1 1 - v 0 1 * v 1 0 + (v 0 2 * v 1 3 - v 0 3 * v 1 2)
  map_update_add' := by
    intro _ v i x y
    fin_cases i <;> simp <;> ring
  map_update_smul' := by
    intro _ v i c x
    fin_cases i <;> simp <;> ring
  map_eq_zero_of_eq' := by
    intro v i j hv hij
    fin_cases i <;> fin_cases j <;> simp_all <;> ring

/-- The standard basis `(e₁, f₁, e₂, f₂)` of `ℚ⁴`. -/
def v₄ : Fin (2 * 2) → Fin 4 → ℚ := fun i => Pi.single (Fin.cast (by norm_num) i) 1

/-- The full antisymmetrisation of `ω^1 ⊗ ω`, `ω` the standard form, at `(e₁, f₁, e₂, f₂)`
is `8 = 2! 2! · 2` (24 permutations, evaluated by the kernel). -/
theorem stdForm_alternization_sum :
    (∑ σ : Equiv.Perm (Fin (2 * 1) ⊕ Fin 2), (Equiv.Perm.sign σ : ℤ) *
      (stdForm (fun i => (v₄ ∘ ⇑(finSumFinEquiv.trans (finCongr (by omega))))
          (σ (Sum.inl (Fin.cast (by norm_num) i)))) *
        stdForm (fun i => (v₄ ∘ ⇑(finSumFinEquiv.trans (finCongr (by omega))))
          (σ (Sum.inr i)))) : ℚ) = 8 := by
  decide +kernel

/-- `d = 2`: the second wedge power of the standard form on `ℚ⁴` takes the value `2! = 2` at
`(e₁, f₁, e₂, f₂)` (shuffle-sum convention; the recursion step beyond `d = 1`).
Catalogue: nt-con-liouville-volume-form. -/
theorem wedgePow_two_stdForm : stdForm.wedgePow 2 v₄ = 2 := by
  have key := congrArg (fun f => LinearMap.mul' ℚ ℚ
      (f (v₄ ∘ ⇑(finSumFinEquiv.trans (finCongr (by omega : 2 * 1 + 2 = 2 * 2))))))
    (MultilinearMap.domCoprod_alternization_eq (stdForm.wedgePow 1) stdForm)
  simp only [MultilinearMap.alternatization_apply, map_sum, MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply, Units.smul_def, map_zsmul, LinearMap.mul'_apply,
    AlternatingMap.coe_multilinearMap, Fintype.card_fin, map_nsmul, AlternatingMap.smul_apply,
    wedgePow_one_apply] at key
  rw [AlternatingMap.wedgePow, AlternatingMap.domDomCongr_apply,
    LinearMap.compAlternatingMap_apply]
  simp only [zsmul_eq_mul] at key
  rw [stdForm_alternization_sum, nsmul_eq_mul] at key
  simp only [Nat.mul_one, Nat.factorial_two, Nat.cast_mul, Nat.cast_ofNat] at key
  linarith

end CoadjointOrbitSanity

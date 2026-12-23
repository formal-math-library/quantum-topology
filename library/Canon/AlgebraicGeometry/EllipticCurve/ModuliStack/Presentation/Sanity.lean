import Canon.AlgebraicGeometry.EllipticCurve.ModuliStack.Presentation
import Canon.AlgebraicGeometry.Group.Multiplicative
import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.Tactic.LinearCombination

universe u

open CategoryTheory Limits Opposite MonoidalCategory MvPolynomial AlgebraicGeometry
open scoped TensorProduct LaurentPolynomial MonObj DualNumber

noncomputable section

namespace WeierstrassCurve

variable {R : Type u} [CommRing R]

/-- Mathlib's `c₄`, `c₆` of `C_{c₄,c₆}` are `6⁴c₄` and `6⁶c₆`: the source's `c_k` are Mathlib's
rescaled by `λ = 6`. -/
theorem c₄_c₆_ofC₄C₆ (c₄ c₆ : R) :
    (ofC₄C₆ c₄ c₆).c₄ = 6 ^ 4 * c₄ ∧ (ofC₄C₆ c₄ c₆).c₆ = 6 ^ 6 * c₆ := by
  constructor <;> simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, ofC₄C₆] <;> ring

/-- `C_{1,1} : y² = x³ - 27x - 54 = (x + 3)²(x - 6)` over `ℚ` is nodal at `(-3, 0)`. -/
theorem ofC₄C₆_one_one_singular :
    (ofC₄C₆ (1 : ℚ) 1).toAffine.Equation (-3) 0 ∧
      ¬(ofC₄C₆ (1 : ℚ) 1).toAffine.Nonsingular (-3) 0 := by
  rw [Affine.nonsingular_iff', Affine.equation_iff']
  simp only [ofC₄C₆]
  norm_num

/-- `1728 Δ = c₄³ - c₆²`, the defining equation of the discriminant. -/
theorem mul_discriminantC₄C₆ [Invertible (6 : R)] (c₄ c₆ : R) :
    1728 * discriminantC₄C₆ c₄ c₆ = c₄ ^ 3 - c₆ ^ 2 := by
  have h : (6 : R) ^ 6 * ⅟(6 : R) ^ 6 = 1 := by rw [← mul_pow, mul_invOf_self, one_pow]
  unfold discriminantC₄C₆
  linear_combination (c₄ ^ 3 - c₆ ^ 2) * h

/-- Mathlib's discriminant of `C_{c₄,c₆}` is `6¹² Δ`. -/
theorem Δ_ofC₄C₆ [Invertible (6 : R)] (c₄ c₆ : R) :
    (ofC₄C₆ c₄ c₆).Δ = 6 ^ 12 * discriminantC₄C₆ c₄ c₆ := by
  have h : (6 : R) ^ 6 * ⅟(6 : R) ^ 6 = 1 := by rw [← mul_pow, mul_invOf_self, one_pow]
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, ofC₄C₆, discriminantC₄C₆]
  linear_combination (-27 * 6 ^ 6 * (c₄ ^ 3 - c₆ ^ 2)) * h

/-- `C_{c₄,c₆}` is an elliptic curve exactly when `Δ` is invertible. -/
theorem isElliptic_ofC₄C₆_iff [Invertible (6 : R)] (c₄ c₆ : R) :
    (ofC₄C₆ c₄ c₆).IsElliptic ↔ IsUnit (discriminantC₄C₆ c₄ c₆) := by
  rw [isElliptic_iff, Δ_ofC₄C₆, IsUnit.mul_iff]
  exact and_iff_right ((isUnit_of_invertible (6 : R)).pow 12)

/-- `Δ = 0` for the nodal `C_{1,1}` and `Δ ≠ 0` for `C_{1,0}` over `ℚ`. -/
theorem discriminantC₄C₆_rat :
    letI : Invertible (6 : ℚ) := invertibleOfNonzero (by norm_num)
    discriminantC₄C₆ (1 : ℚ) 1 = 0 ∧ discriminantC₄C₆ (1 : ℚ) 0 ≠ 0 := by
  simp only [discriminantC₄C₆]
  norm_num

variable (k : Type u) [CommRing k]

/-- The coaction has weights `4` and `6`: `c₄ ↦ c₄ ⊗ T⁴`, `c₆ ↦ c₆ ⊗ T⁶`. -/
theorem c₄c₆Coaction_X :
    c₄c₆Coaction k (algebraMap (MvPolynomial (Fin 2) k) (c₄c₆Ring k) (X 0)) =
        algebraMap (MvPolynomial (Fin 2) k) (c₄c₆Ring k) (X 0) ⊗ₜ LaurentPolynomial.T 4 ∧
      c₄c₆Coaction k (algebraMap (MvPolynomial (Fin 2) k) (c₄c₆Ring k) (X 1)) =
        algebraMap (MvPolynomial (Fin 2) k) (c₄c₆Ring k) (X 1) ⊗ₜ LaurentPolynomial.T 6 := by
  simp [c₄c₆Coaction, IsLocalization.Away.liftAlgHom_apply]

/-- `c₄³ - c₆² = 1728Δ` has weight `12`. -/
theorem c₄c₆Coaction_discriminant :
    c₄c₆Coaction k (algebraMap (MvPolynomial (Fin 2) k) (c₄c₆Ring k) (X 0 ^ 3 - X 1 ^ 2)) =
      algebraMap (MvPolynomial (Fin 2) k) (c₄c₆Ring k) (X 0 ^ 3 - X 1 ^ 2) ⊗ₜ
        LaurentPolynomial.T 12 := by
  simp [c₄c₆Coaction, IsLocalization.Away.liftAlgHom_apply, Algebra.TensorProduct.tmul_pow,
    LaurentPolynomial.T_pow, TensorProduct.sub_tmul]

/-- The action is pinned by its comorphism: there is at most one. -/
theorem subsingleton_c₄C₆GmAction : Subsingleton (C₄C₆GmAction k) :=
  ⟨fun ⟨⟨a, _, _⟩, ha⟩ ⟨⟨b, _, _⟩, hb⟩ => by
    obtain rfl : a = b := Over.OverMorphism.ext (ha.trans hb.symm)
    rfl⟩

namespace C₄C₆GmAction

/-- Behrens's presentation: `𝔾ₘ` acting on `Spec ℤ[1/6][c₄, c₆, Δ⁻¹]` by `c_j ↦ λ^j c_j`, whose
quotient stack is `(M_ell)_{ℤ[1/6]}`.
See more: Behrens, Topological modular and automorphic forms, p. 11, prose. -/
def zSixth : C₄C₆GmAction (Localization.Away (6 : ℤ)) :=
  ofCoaction (Localization.Away (6 : ℤ))

end C₄C₆GmAction

end WeierstrassCurve

namespace AlgebraicGeometry.EllipticCurve

/-- Every elliptic curve is a generalized elliptic curve, with smooth locus the whole curve. -/
theorem exists_generalized {R : CommRingCat.{u}} (E : EllipticCurve R) :
    ∃ C : Generalized R, C.curve = E.obj.right ∧ C.smoothLocus = E.obj.right := by
  let _ : GrpObj E.obj.right := E.grpObj
  have _ : SmoothOfRelativeDimension 1 E.obj.right.hom := E.property.2.1
  have _ : Smooth E.obj.right.hom := SmoothOfRelativeDimension.smooth 1 E.obj.right.hom
  exact ⟨{ curve := E.obj.right, smoothLocus := E.obj.right, incl := 𝟙 _
           isProper := E.property.1, flat := inferInstance
           locallyOfFinitePresentation := inferInstance
           geometricallyConnected := E.property.2.2.1
           isOpenImmersion := by change IsOpenImmersion (𝟙 E.obj.right.left); infer_instance
           smooth := E.property.2.1
           le_opensRange := fun j _ _ => by
             intro p _
             exact ⟨p, rfl⟩
           modObj := .regular _
           smul_incl := by
             rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]; rfl
           fibre := fun K _ _ s => Or.inl fun x => ⟨x, Category.comp_id x⟩ }, rfl, rfl⟩

/-- A non-smooth `K̄`-point forces the Néron branch of `fibre`: `C^sm(K̄) ≅ K̄ˣ × ℤ/n` with
`n > 0`. -/
theorem Generalized.singular_fibre {R : CommRingCat.{u}} (C : Generalized R) (K : Type u)
    [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec R) (x : Over.mk s ⟶ C.curve)
    (hx : ¬∃ y, y ≫ C.incl = x) :
    ∃ n : ℕ, 0 < n ∧ Nonempty ((Over.mk s ⟶ C.smoothLocus) ≃* Kˣ × Multiplicative (ZMod n)) := by
  rcases C.fibre K s with h | ⟨n, hn, he, -⟩
  · exact (hx (h x)).elim
  · exact ⟨n, hn, he⟩

/-- A geometric fibre has finitely many non-smooth `K̄`-points (none, or the `n > 0` of an
`n`-gon). -/
theorem Generalized.finite_nonsmooth {R : CommRingCat.{u}} (C : Generalized R) (K : Type u)
    [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec R) :
    Finite {x : Over.mk s ⟶ C.curve // ¬∃ y, y ≫ C.incl = x} := by
  rcases C.fibre K s with h | ⟨n, hn, -, hc, -⟩
  · have : IsEmpty {x : Over.mk s ⟶ C.curve // ¬∃ y, y ≫ C.incl = x} := ⟨fun x => x.2 (h x.1)⟩
    infer_instance
  · exact Nat.finite_of_card_ne_zero (by omega)

/-- On `M̄_ell` a singular geometric fibre is a Néron `1`-gon: an `n`-gon has `n = 1`. -/
theorem compactifiedModuli.eq_one_of_neron {R : CommRingCat.{u}} (C : compactifiedModuli R)
    (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec R) (n : ℕ) (hn : 0 < n)
    (hc : Nat.card {x : Over.mk s ⟶ C.of.obj.curve // ¬∃ y, y ≫ C.of.obj.incl = x} = n) :
    n = 1 := by
  have := C.of.property K s
  omega

/-- `ℚ[T, T⁻¹] → ℚ`, `T ↦ 2`, the point `λ = 2` of `𝔾ₘ(ℚ)`. -/
def evalTwo : ℚ[T;T⁻¹] →ₐ[ℚ] ℚ :=
  AddMonoidAlgebra.lift ℚ ℚ ℤ ((Units.coeHom ℚ).comp (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero)))

/-- Non-instance: `λ = 2 ∈ 𝔾ₘ(ℚ)` is not a point of `Ĝ_m`, since it is not `1` at `Spec ℚ`. -/
theorem two_not_mem_formalMultiplicativePoints :
    Spec.mapMulEquiv (WithConv.toConv evalTwo) ∉
      formalMultiplicativePoints (.of ℚ) ((Spec (.of ℚ)).asOver (Spec (.of ℚ))) := by
  intro h
  have h1 : Spec.map (CommRingCat.ofHom evalTwo.toRingHom) =
      Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ)) ≫
        Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom ℚ ℚ[T;T⁻¹]).toRingHom) :=
    congrArg CommaMorphism.left ((Category.id_comp _).symm.trans (h ℚ _ (𝟙 _)))
  rw [← Spec.map_comp] at h1
  have h2 := congrArg (fun φ => φ.hom (LaurentPolynomial.T 1)) (Spec.map_injective h1)
  change evalTwo (LaurentPolynomial.T 1) =
    algebraMap ℚ ℚ (Bialgebra.counitAlgHom ℚ ℚ[T;T⁻¹] (LaurentPolynomial.T 1)) at h2
  have h3 : evalTwo (LaurentPolynomial.T 1) = 2 := by
    change AddMonoidAlgebra.lift ℚ ℚ ℤ _ (AddMonoidAlgebra.single 1 1) = 2
    rw [AddMonoidAlgebra.lift_single]
    simp
  have h4 : Bialgebra.counitAlgHom ℚ ℚ[T;T⁻¹] (LaurentPolynomial.T 1) = 1 := by
    change Bialgebra.counitAlgHom ℚ (AddMonoidAlgebra ℚ ℤ) (AddMonoidAlgebra.single 1 1) = 1
    simp
  rw [h3, h4, map_one] at h2
  norm_num at h2

/-- The unit `1 + ε` of `ℚ[ε]`, with inverse `1 - ε`. -/
def onePlusEps : (DualNumber ℚ)ˣ where
  val := 1 + DualNumber.eps
  inv := 1 - DualNumber.eps
  val_inv := by rw [← sq_sub_sq, one_pow, sq, DualNumber.eps_mul_eps, sub_zero]
  inv_val := by rw [mul_comm, ← sq_sub_sq, one_pow, sq, DualNumber.eps_mul_eps, sub_zero]

/-- `ℚ[T, T⁻¹] → ℚ[ε]`, `T ↦ 1 + ε`, the point `1 + ε` of `𝔾ₘ(ℚ[ε])`. -/
def evalOnePlusEps : ℚ[T;T⁻¹] →ₐ[ℚ] DualNumber ℚ :=
  AddMonoidAlgebra.lift ℚ (DualNumber ℚ) ℤ ((Units.coeHom _).comp (zpowersHom _ onePlusEps))

/-- Instance: `1 + ε ∈ 𝔾ₘ(ℚ[ε]/(ε²))` lies in `Ĝ_m`, since `ε` vanishes at every field point. -/
theorem one_add_eps_mem_formalMultiplicativePoints :
    Spec.mapMulEquiv (WithConv.toConv evalOnePlusEps) ∈
      formalMultiplicativePoints (.of ℚ) ((Spec (.of (DualNumber ℚ))).asOver (Spec (.of ℚ))) := by
  intro K _ s k
  rw [← MonObj.comp_one k, ← map_one Spec.mapMulEquiv]
  ext1
  simp only [Over.comp_left]
  rw [← Spec.map_preimage k.left]
  change Spec.map _ ≫ Spec.map (CommRingCat.ofHom evalOnePlusEps.toRingHom) =
    Spec.map _ ≫ Spec.map (CommRingCat.ofHom (WithConv.ofConv 1 : ℚ[T;T⁻¹] →ₐ[ℚ] _).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext1
  set φ := (Spec.preimage k.left).hom
  have hε : φ DualNumber.eps = 0 := by
    rw [← mul_self_eq_zero, ← map_mul, DualNumber.eps_mul_eps, map_zero]
  apply AddMonoidAlgebra.ringHom_ext'
  · exact Subsingleton.elim _ _
  · ext1
    change φ (AddMonoidAlgebra.lift ℚ (DualNumber ℚ) ℤ _ (AddMonoidAlgebra.single 1 1)) =
      (CommRingCat.ofHom (WithConv.ofConv 1 : ℚ[T;T⁻¹] →ₐ[ℚ] _).toRingHom ≫
        Spec.preimage k.left).hom (AddMonoidAlgebra.single 1 1)
    rw [AddMonoidAlgebra.lift_single]
    simp [onePlusEps, hε]

/-- A field point `k` of `Spec A` kills `φ ∈ 𝔾ₘ(A)` iff its ring map sends `φ(T)` to `1`. -/
theorem comp_mapMulEquiv_eq_one_iff {R : CommRingCat.{u}} {A : Type u} [CommRing A]
    [Algebra R A] (φ : R[T;T⁻¹] →ₐ[R] A) (K : Type u) [Field K] (s : Spec (.of K) ⟶ Spec R)
    (k : Over.mk s ⟶ (Spec (.of A)).asOver (Spec R)) :
    k ≫ Spec.mapMulEquiv (WithConv.toConv φ) = 1 ↔
      (Spec.preimage k.left).hom (φ (LaurentPolynomial.T 1)) = 1 := by
  rw [← MonObj.comp_one k, ← map_one Spec.mapMulEquiv]
  set ψ := (Spec.preimage k.left).hom
  have hφ : ∀ a : R, ψ (φ (LaurentPolynomial.C a)) = ψ (algebraMap R A a) := fun a => by
    rw [show LaurentPolynomial.C a = algebraMap R R[T;T⁻¹] a by
      simp only [LaurentPolynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply],
      AlgHom.commutes]
  constructor
  · intro h
    have h1 := congrArg CommaMorphism.left h
    simp only [Over.comp_left] at h1
    rw [← Spec.map_preimage k.left] at h1
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) =
      Spec.map _ ≫ Spec.map (CommRingCat.ofHom (WithConv.ofConv 1 : R[T;T⁻¹] →ₐ[R] A).toRingHom)
      at h1
    rw [← Spec.map_comp, ← Spec.map_comp] at h1
    have h2 := congrArg (fun f => f.hom (LaurentPolynomial.T 1)) (Spec.map_injective h1)
    simpa only [AlgHom.toRingHom_eq_coe, CommRingCat.hom_comp, ConcreteCategory.hom_ofHom,
      RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, AlgHom.convOne_apply,
      LaurentPolynomial.counit_T, map_one] using h2
  · intro h
    have hT : ∀ n : ℤ, ψ (φ (LaurentPolynomial.T n)) = 1 := by
      have hm : ψ (φ (LaurentPolynomial.T (-1))) = 1 := by
        have := congrArg (fun p => ψ (φ p)) (LaurentPolynomial.T_add (R := R) (-1) 1)
        simp only [neg_add_cancel, LaurentPolynomial.T_zero, map_one, map_mul, h,
          mul_one] at this
        exact this.symm
      intro n
      induction n using Int.induction_on with
      | zero => simp only [LaurentPolynomial.T_zero, map_one]
      | succ i ih => rw [LaurentPolynomial.T_add, map_mul, map_mul, ih, h, mul_one]
      | pred i ih => rw [sub_eq_add_neg, LaurentPolynomial.T_add, map_mul, map_mul, ih, hm,
          mul_one]
    ext1
    simp only [Over.comp_left]
    rw [← Spec.map_preimage k.left]
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) =
      Spec.map _ ≫ Spec.map (CommRingCat.ofHom (WithConv.ofConv 1 : R[T;T⁻¹] →ₐ[R] A).toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext1
    refine RingHom.ext fun p => ?_
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq]
    | C_mul_T n a =>
      change ψ (φ _) = ψ ((WithConv.ofConv 1 : R[T;T⁻¹] →ₐ[R] A) _)
      simp only [map_mul, hφ, hT, mul_one, AlgHom.convOne_apply, LaurentPolynomial.counit_C,
        CommSemiring.counit_apply, LaurentPolynomial.counit_T, map_one]

/-- Agreement with Canon's ring-level `Ĝm` (`formalMultiplicativeUnits`,
`AlgebraicGeometry.formalMultiplicativeGroup`): on affine `T = Spec A`, a point `φ` of `𝔾ₘ(A)`
lies in `Ĝ_m(T)` exactly when `φ(T) - 1` is nilpotent. -/
theorem mem_formalMultiplicativePoints_spec_iff {R : CommRingCat.{u}} {A : Type u} [CommRing A]
    [Algebra R A] (φ : R[T;T⁻¹] →ₐ[R] A) :
    Spec.mapMulEquiv (WithConv.toConv φ) ∈
        formalMultiplicativePoints R ((Spec (.of A)).asOver (Spec R)) ↔
      IsNilpotent (φ (LaurentPolynomial.T 1) - 1) := by
  constructor
  · intro h
    rw [← mem_nilradical, nilradical_eq_sInf, Submodule.mem_sInf]
    intro (p : Ideal A) hp
    have : p.IsPrime := hp
    let k : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A p.ResidueField)) ≫
        ((Spec (.of A)).asOver (Spec R)).hom) ⟶ (Spec (.of A)).asOver (Spec R) :=
      Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap A p.ResidueField))) rfl
    have h1 := (comp_mapMulEquiv_eq_one_iff φ p.ResidueField _ k).1 (h _ _ k)
    rw [← Ideal.ker_algebraMap_residueField p, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
    change (Spec.preimage (Spec.map (CommRingCat.ofHom (algebraMap A p.ResidueField)))).hom
      (φ (LaurentPolynomial.T 1)) = 1 at h1
    rwa [Spec.preimage_map, CommRingCat.hom_ofHom] at h1
  · intro h K _ s k
    rw [comp_mapMulEquiv_eq_one_iff]
    have := (h.map (Spec.preimage k.left).hom).eq_zero
    rwa [map_sub, map_one, sub_eq_zero] at this

/-- The same agreement with the unit `φ(T)` and Canon's `Ĝm(A) = formalMultiplicativeUnits A`. -/
theorem mem_formalMultiplicativePoints_spec_iff_mem_formalMultiplicativeUnits
    {R : CommRingCat.{u}} {A : Type u} [CommRing A] [Algebra R A] (φ : R[T;T⁻¹] →ₐ[R] A) :
    Spec.mapMulEquiv (WithConv.toConv φ) ∈
        formalMultiplicativePoints R ((Spec (.of A)).asOver (Spec R)) ↔
      ((LaurentPolynomial.isUnit_T 1).map φ).unit ∈ formalMultiplicativeUnits A :=
  mem_formalMultiplicativePoints_spec_iff φ

attribute [local instance] grpObj

/-- Forgetting `τ` is faithful, maps of trivialized
elliptic curves with the same underlying isomorphism are equal. -/
theorem Trivialized.Hom.ext_of_iso {R : CommRingCat.{u}} {X Y : Trivialized R} (f g : X ⟶ Y)
    (h : f.iso = g.iso) : f = g :=
  Trivialized.Hom.ext h

/-- The compatibility `triv_comp` bites: a map `(E, τ) ⟶ (E, τ')` over `𝟙 E` forces `τ' = τ`. -/
theorem Trivialized.Hom.triv_eq_of_iso_eq_refl {R : CommRingCat.{u}} (X : Trivialized R)
    (τ' : X.E.formalGroup ≅ formalMultiplicativeGroup R)
    (f : X ⟶ (⟨X.E, τ'⟩ : Trivialized R)) (hf : f.iso = Iso.refl _) : τ' = X.triv := by
  ext T x
  refine f.triv_comp T.unop x x ?_
  rw [hf]
  simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Under.id_right]
  exact (Category.comp_id _).symm

/-- Degenerate: over the zero ring, `Spec 0 = ∅` pointed by the identity is an elliptic curve. -/
def zeroRingCurve : EllipticCurve (CommRingCat.of PUnit.{u + 1}) :=
  ⟨Under.mk (𝟙 (𝟙_ (Over (Spec (CommRingCat.of PUnit.{u + 1}))))),
    ⟨by change IsProper (𝟙 (Spec (CommRingCat.of PUnit.{u + 1}))); infer_instance,
      ⟨fun x => spec_punit_isEmpty.elim x⟩,
      ⟨by
        intro K _ y _ _ _ _
        exact spec_punit_isEmpty.elim (y (show Spec (.of K) from IsLocalRing.closedPoint K))⟩,
      ⟨GrpObj.instTensorUnit, rfl⟩⟩⟩

/-- Degenerate: the empty generalized elliptic curve over the zero ring. -/
def generalizedZeroRing : Generalized (CommRingCat.of PUnit.{u + 1}) :=
  Classical.choose (exists_generalized zeroRingCurve)

/-- Degenerate: the identity map of the empty generalized elliptic curve. -/
def generalizedZeroRingHom : Generalized.Hom generalizedZeroRing.{u} generalizedZeroRing :=
  𝟙 generalizedZeroRing

/-- Over the zero ring every `Spec 0`-scheme is empty, so its hom-sets are subsingletons. -/
theorem subsingleton_hom_zeroRing (T Y : Over (Spec (CommRingCat.of PUnit.{u + 1}))) :
    Subsingleton (T ⟶ Y) := by
  have : IsEmpty T.left := Function.isEmpty T.hom.base
  exact ⟨fun f g => Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _)⟩

/-- The map between schemes over the zero ring (the source is empty). -/
def zeroRingHom (T Y : Over (Spec (CommRingCat.of PUnit.{u + 1}))) : T ⟶ Y :=
  have : IsEmpty T.left := Function.isEmpty T.hom.base
  Over.homMk (isInitialOfIsEmpty.to _) (isInitialOfIsEmpty.hom_ext _ _)

/-- The map between generalized elliptic curves over the zero ring. -/
def Generalized.zeroRingHom (C D : Generalized (CommRingCat.of PUnit.{u + 1})) : C ⟶ D :=
  have := subsingleton_hom_zeroRing
  { map := EllipticCurve.zeroRingHom _ _
    smoothMap := EllipticCurve.zeroRingHom _ _
    incl_comp := Subsingleton.elim _ _
    isMonHom := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    smul_comp := Subsingleton.elim _ _ }

/-- Degenerate, decided: over the zero ring all generalized elliptic curves are isomorphic. -/
theorem Generalized.nonempty_iso_zeroRing (C D : Generalized (CommRingCat.of PUnit.{u + 1})) :
    Nonempty (C ≅ D) :=
  have := subsingleton_hom_zeroRing.{u}
  ⟨{ hom := zeroRingHom C D
     inv := zeroRingHom D C
     hom_inv_id := Generalized.Hom.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
     inv_hom_id := Generalized.Hom.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) }⟩

/-- Over the zero ring `Ê(T)` is trivial. -/
theorem subsingleton_formalGroup_zeroRing (T : (Over (Spec (CommRingCat.of PUnit.{u + 1})))ᵒᵖ) :
    Subsingleton (zeroRingCurve.formalGroup.obj T) :=
  haveI := subsingleton_hom_zeroRing T.unop zeroRingCurve.obj.right
  ⟨fun a b => Subtype.ext (Subsingleton.elim (α := T.unop ⟶ zeroRingCurve.obj.right) a.1 b.1)⟩

/-- Over the zero ring `Ĝ_m(T)` is trivial. -/
theorem subsingleton_formalMultiplicativeGroup_zeroRing
    (T : (Over (Spec (CommRingCat.of PUnit.{u + 1})))ᵒᵖ) :
    Subsingleton ((formalMultiplicativeGroup (CommRingCat.of PUnit.{u + 1})).obj T) :=
  haveI := subsingleton_hom_zeroRing T.unop
    (multiplicativeGroupSchemeOver (CommRingCat.of PUnit.{u + 1}))
  ⟨fun a b => Subtype.ext (Subsingleton.elim
    (α := T.unop ⟶ multiplicativeGroupSchemeOver (CommRingCat.of PUnit.{u + 1})) a.1 b.1)⟩

/-- Degenerate: over the zero ring `Ê` and `Ĝ_m` are both the trivial group functor. -/
def trivZeroRing :
    zeroRingCurve.formalGroup ≅ formalMultiplicativeGroup (CommRingCat.of PUnit.{u + 1}) :=
  NatIso.ofComponents
    (fun T =>
      haveI := subsingleton_formalGroup_zeroRing T
      haveI := subsingleton_formalMultiplicativeGroup_zeroRing T
      MulEquiv.toGrpIso
        { toFun := fun _ => 1
          invFun := fun _ => 1
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _
          map_mul' := fun _ _ => Subsingleton.elim _ _ })
    (fun {_ T'} _ =>
      have := subsingleton_formalMultiplicativeGroup_zeroRing T'
      GrpCat.ext fun _ => Subsingleton.elim _ _)

/-- Degenerate: the empty elliptic curve over the zero ring with its (unique) trivialization. -/
def trivializedZeroRing : Trivialized (CommRingCat.of PUnit.{u + 1}) :=
  ⟨zeroRingCurve, trivZeroRing⟩

/-- Degenerate: the identity map of the trivialized empty elliptic curve. -/
def trivializedZeroRingHom : Trivialized.Hom trivializedZeroRing.{u} trivializedZeroRing :=
  𝟙 trivializedZeroRing

end AlgebraicGeometry.EllipticCurve

namespace ComplementaryLemmas.GeneralizedEllipticCurve

/-- The group `K̄ˣ × ℤ/m` determines the order `m` of its component group. -/
theorem dvd_of_mulEquiv {K : Type u} [Field K] [IsAlgClosed K] {m n : ℕ} (hn : 0 < n)
    (e : Kˣ × Multiplicative (ZMod m) ≃* Kˣ × Multiplicative (ZMod n)) : n ∣ m := by
  have hpow (k : ℕ) (z : Multiplicative (ZMod k)) : z ^ k = 1 := by
    rw [← ofAdd_toAdd z, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]
  let x := e.symm (1, Multiplicative.ofAdd 1)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((x.1 ^ m : Kˣ) : K) hn
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hz
    exact (x.1 ^ m).ne_zero hz.symm
  have hx : x ^ m = (Units.mk0 z hz0, 1) ^ n := by
    ext1
    · ext1
      exact hz.symm
    · exact (hpow m _).trans (one_pow n).symm
  have h := congrArg (fun y => (e y).2) hx
  simp only [map_pow, Prod.pow_snd, hpow] at h
  rw [MulEquiv.apply_symm_apply, ← ofAdd_nsmul, ofAdd_eq_one, nsmul_eq_mul, mul_one] at h
  exact (ZMod.natCast_eq_zero_iff m n).1 h

/-- **A degenerate fibre is a Néron polygon with as many nodes as components**: if a geometric fibre
has a singular point and `C^sm(K̄) ≅ K̄ˣ × ℤ/n`, then it has exactly `n` singular points. -/
theorem natCard_nonsmooth {R : CommRingCat.{u}} (C : EllipticCurve.Generalized R) (K : Type u)
    [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec R) {n : ℕ} (hn : 0 < n)
    (e : (Over.mk s ⟶ C.smoothLocus) ≃* Kˣ × Multiplicative (ZMod n))
    (x : Over.mk s ⟶ C.curve) (hx : ¬∃ y, y ≫ C.incl = x) :
    Nat.card {x : Over.mk s ⟶ C.curve // ¬∃ y, y ≫ C.incl = x} = n := by
  rcases C.fibre K s with h | ⟨m, hm, ⟨e'⟩, hc, -⟩
  · exact (hx (h x)).elim
  · exact hc.trans (Nat.dvd_antisymm (dvd_of_mulEquiv hm (e.symm.trans e'))
      (dvd_of_mulEquiv hn (e'.symm.trans e)))

end ComplementaryLemmas.GeneralizedEllipticCurve

end


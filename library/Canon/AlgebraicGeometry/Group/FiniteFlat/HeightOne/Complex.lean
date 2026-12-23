import Canon.AlgebraicGeometry.Group.FiniteFlat.HeightOne
import Canon.Lemmas.GroupScheme.TangentPower
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.Double
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

universe u

open CategoryTheory TensorProduct KaehlerDifferential

noncomputable section

namespace KaehlerDifferential

variable (k : Type u) [CommRing k] (R : Type u) [CommRing R] [Algebra k R]

/-- `d` on the presentation `R →₀ R ↠ Ω[R⁄k]` (`single a b ↦ b da`): `single a b ↦ db ∧ da`.
See more: milne-adt, p. 268, prose, unnumbered.
Catalogue: nt-def-sheaf-of-closed-differential-forms. -/
def exteriorDFinsupp : (R →₀ R) →ₗ[k] ExteriorAlgebra R Ω[R⁄k] :=
  Finsupp.lsum k fun a => LinearMap.mulRight k (ExteriorAlgebra.ι R (D k R a)) ∘ₗ
    ((ExteriorAlgebra.ι R).restrictScalars k ∘ₗ (D k R : R →ₗ[k] Ω[R⁄k]))

/-- The exterior derivative `d : Ω¹_{X/S} → Ω²_{X/S} ⊆ ⋀Ω¹_{X/S}`, `d(b da) = db ∧ da` (`k`-linear).
See more: milne-adt, p. 268, prose, unnumbered.
Catalogue: nt-def-sheaf-of-closed-differential-forms. -/
def exteriorD : Ω[R⁄k] →ₗ[k] ExteriorAlgebra R Ω[R⁄k] :=
  ((kerTotal k R).restrictScalars k).liftQ (exteriorDFinsupp k R) (fun x hx => by
    rw [Submodule.restrictScalars_mem] at hx
    suffices h : ∀ s : R, exteriorDFinsupp k R (s • x) = 0 by
      simpa only [one_smul, LinearMap.mem_ker] using h 1
    induction hx using Submodule.span_induction with
    | mem g hg =>
      intro s
      rcases hg with ((⟨⟨x, y⟩, rfl⟩ | ⟨⟨x, y⟩, rfl⟩) | ⟨r, rfl⟩) <;>
        simp only [exteriorDFinsupp, smul_add, smul_sub, Finsupp.smul_single, smul_eq_mul,
          mul_one, map_add, map_sub, Finsupp.lsum_single, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.mulRight_apply, LinearMap.coe_restrictScalars, Derivation.coeFn_coe]
      · rw [mul_add, sub_self]
      · simp only [Derivation.leibniz, map_add, map_smul, add_mul, mul_add, smul_mul_assoc,
          mul_smul_comm]
        linear_combination (norm := module)
          s • ExteriorAlgebra.ι_add_mul_swap (R := R) (D k R x) (D k R y)
      · rw [Derivation.map_algebraMap, map_zero, mul_zero]
    | zero => simp only [smul_zero, map_zero, implies_true]
    | add x y _ _ hx hy => intro s; rw [smul_add, map_add, hx, hy, add_zero]
    | smul a x _ hx => intro s; rw [smul_smul]; exact hx _)
    ∘ₗ (Submodule.Quotient.restrictScalarsEquiv k (kerTotal k R)).symm.toLinearMap
    ∘ₗ (quotKerTotalEquiv k R).symm.toLinearMap.restrictScalars k

/-- `Ω¹_{X/S,cl} = Ker(d : Ω¹_{X/S} → Ω²_{X/S})`, the closed `1`-forms over `X`, a `k`-submodule.
See more: milne-adt, p. 268, prose, unnumbered.
Catalogue: nt-def-sheaf-of-closed-differential-forms. -/
def closedForms : Submodule k Ω[R⁄k] := LinearMap.ker (exteriorD k R)

/-- `Ω¹_{X'/S}`: the group `Ω¹_{X/S}` on `X' = X`, with `f ∈ O_X` acting as `fᵖ`.
See more: milne-adt, p. 268, prose, unnumbered.
Catalogue: nt-def-sheaf-of-closed-differential-forms. -/
def FrobeniusTwist (p : ℕ) : Type u := Ω[R⁄k]

variable (p : ℕ) [Fact p.Prime] [CharP R p]

/-- The group `Ω¹_{X'/S}` is `Ω¹_{X/S}`. See more: milne-adt, p. 268, prose, unnumbered.
Catalogue: nt-def-sheaf-of-closed-differential-forms. -/
instance : AddCommGroup (FrobeniusTwist k R p) := inferInstanceAs (AddCommGroup Ω[R⁄k])

/-- `O_X` acts on `Ω¹_{X'/S}` by `f • ω = fᵖ ω`. See more: milne-adt, p. 268, prose, unnumbered.
Catalogue: nt-def-sheaf-of-closed-differential-forms. -/
instance : Module R (FrobeniusTwist k R p) := Module.compHom Ω[R⁄k] (frobenius R p)

/-- The identity `Ω¹_{X'/S} → Ω¹_{X/S}` of groups. See more: milne-adt, p. 268, prose, unnumbered.
Catalogue: nt-def-sheaf-of-closed-differential-forms. -/
def FrobeniusTwist.untwist : FrobeniusTwist k R p →+ Ω[R⁄k] := AddMonoidHom.id _

/-- `Ω¹_{X'/S,cl}`: the closed forms as an `O_X`-submodule of `Ω¹_{X'/S}` (`d(fᵖω) = fᵖ dω`).
See more: milne-adt, p. 268, prose, unnumbered.
Catalogue: nt-def-sheaf-of-closed-differential-forms. -/
def closedFormsTwist : Submodule R (FrobeniusTwist k R p) where
  carrier := FrobeniusTwist.untwist k R p ⁻¹' closedForms k R
  add_mem' ha hb := by simp only [Set.mem_preimage, map_add] at *; exact add_mem ha hb
  zero_mem' := by simp only [Set.mem_preimage, map_zero]; exact zero_mem _
  smul_mem' r ω hω := by
    simp only [Set.mem_preimage, closedForms, SetLike.mem_coe, LinearMap.mem_ker] at hω ⊢
    change exteriorD k R (frobenius R p r • FrobeniusTwist.untwist k R p ω) = 0
    have hD : D k R (frobenius R p r) = 0 := by
      rw [frobenius_def, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul R, CharP.cast_eq_zero,
        zero_smul]
    have key (x : R →₀ R) : exteriorDFinsupp k R (frobenius R p r • x) =
        frobenius R p r • exteriorDFinsupp k R x := by
      induction x using Finsupp.induction_linear with
      | zero => simp only [smul_zero, map_zero]
      | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
      | single a b =>
        simp only [exteriorDFinsupp, Finsupp.smul_single, smul_eq_mul, Finsupp.coe_lsum,
          LinearMap.coe_comp, LinearMap.coe_restrictScalars, Derivation.coeFn_coe,
          Function.comp_apply, map_zero, LinearMap.mulRight_apply,
          Finsupp.sum_single_index, Derivation.leibniz, hD, smul_zero, add_zero, map_smul,
          Algebra.smul_mul_assoc]
    obtain ⟨q, hq⟩ := (quotKerTotalEquiv k R).surjective (FrobeniusTwist.untwist k R p ω)
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    rw [← hq] at hω ⊢
    rw [← map_smul (quotKerTotalEquiv k R), ← map_smul (kerTotal k R).mkQ]
    simp only [exteriorD, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Submodule.mkQ_apply,
      Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.liftQ_apply] at hω ⊢
    rw [key, hω, smul_zero]

/-- A Cartier operator `C : Ω¹_{X'/S,cl} → Ω¹_{X/S}`: (i) `C(fᵖω) = f C(ω)`, (ii) `C(ω) = 0` iff `ω`
is exact, (iii) `C(f^{p-1} df) = df`; unique and existing for `X/S` smooth, `S` perfect (III 5.8).
See more: milne-adt, p. 270, prose, unnumbered.
Catalogue: nt-con-the-map-0-1-n-1-x-s-cl-n-1-x-s. -/
structure CartierOperator where
  /-- `C`, `O_X`-linear `Ω¹_{X'/S,cl} → Ω¹_{X/S}`: law (i). -/
  toLinearMap : closedFormsTwist k R p →ₗ[R] Ω[R⁄k]
  /-- Law (ii): `C(ω) = 0` iff `ω = df` for some `f`. -/
  map_eq_zero_iff (ω : closedFormsTwist k R p) :
    toLinearMap ω = 0 ↔ ∃ f : R, D k R f = FrobeniusTwist.untwist k R p ω
  /-- Law (iii): `C(f^{p-1} df) = df`. -/
  map_eq_D (f : R) (ω : closedFormsTwist k R p)
    (h : FrobeniusTwist.untwist k R p ω = f ^ (p - 1) • D k R f) : toLinearMap ω = D k R f

end KaehlerDifferential

namespace PLieAlgebra

variable (k : Type u) [CommRing k] {R : Type u} [CommRing R] [Algebra k R] {p : ℕ}
  [Fact p.Prime] [CharP R p]

/-- `∇₁ : n ⊗ Ω¹_{X'/S,cl} → n ⊗ Ω¹_{X/S}`, `n ⊗ ω ↦ n^(p) ⊗ ω` (additive, `p`-semilinear).
See more: milne-adt, p. 270, prose, unnumbered.
Catalogue: nt-con-the-map-0-1-n-1-x-s-cl-n-1-x-s. -/
def nablaOne (L : PLieAlgebra R p) :
    L.carrier ⊗[R] closedFormsTwist k R p →+ L.carrier ⊗[R] Ω[R⁄k] :=
  liftAddHom (AddMonoidHom.mk' (fun n => AddMonoidHom.mk'
      (fun ω => L.pMap n ⊗ₜ FrobeniusTwist.untwist k R p ω)
      fun _ _ => by rw [Submodule.coe_add, map_add, tmul_add])
      fun _ _ => by ext; simp only [map_add, add_tmul, AddMonoidHom.mk'_apply,
        AddMonoidHom.add_apply])
    fun r n ω => by simp only [AddMonoidHom.mk'_apply, LinearMap.map_smulₛₗ]; exact smul_tmul _ _ _

variable {k}

/-- `∇ = ∇₀ - ∇₁ : n ⊗ Ω¹_{X'/S,cl} → n ⊗ Ω¹_{X/S}`, `∇₀ = 1 ⊗ C`:
`∇(n ⊗ ω) = n ⊗ Cω - n^(p) ⊗ ω`.
See more: milne-adt, p. 270, prose, unnumbered.
Catalogue: nt-con-the-map-0-1-n-1-x-s-cl-n-1-x-s. -/
def nabla (L : PLieAlgebra R p) (C : CartierOperator k R p) :
    L.carrier ⊗[R] closedFormsTwist k R p →+ L.carrier ⊗[R] Ω[R⁄k] :=
  (C.toLinearMap.lTensor L.carrier).toAddMonoidHom - L.nablaOne k

/-- `U^•(N) = (n ⊗ Ω¹_{X'/S,cl} →∇→ n ⊗ Ω¹_{X/S})` in degrees `0`, `1`, a complex of abelian groups
(sections over `X`); `n = L` is the p-Lie algebra of `N`.
See more: milne-adt, p. 271, prose, unnumbered.
Catalogue: nt-con-the-complex-u-n. -/
def uComplex (L : PLieAlgebra R p) (C : CartierOperator k R p) :
    CochainComplex AddCommGrpCat.{u} ℤ :=
  HomologicalComplex.double (AddCommGrpCat.ofHom (L.nabla C))
    (show (ComplexShape.up ℤ).Rel 0 1 from rfl)

end PLieAlgebra

namespace Module

variable (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] (p : ℕ)
  [Fact p.Prime] [CharP R p]

/-- `V(M^(p))` by its functor of points: `B ↦ {p-semilinear maps M^∨ → B} = Hom_R(M^(p)∨, B)`.
See more: milne-adt, p. 271, prose, unnumbered.
Catalogue: nt-con-the-complex-v-n-d. -/
def vectorGroupFrobeniusTwist : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u} where
  obj B := AddCommGrpCat.of (Module.Dual R M →ₛₗ[(algebraMap R B).comp (frobenius R p)] B)
  map {B B'} f := AddCommGrpCat.ofHom
    { toFun t :=
        { toFun y := f.hom (t y)
          map_add' y z := by rw [map_add, map_add]
          map_smul' r y := by
            simp only [LinearMap.map_smulₛₗ, smul_eq_mul, map_mul, RingHom.coe_comp,
              Function.comp_apply, AlgHom.commutes] }
      map_zero' := by
        ext; simp only [LinearMap.zero_apply, map_zero, LinearMap.coe_mk, AddHom.coe_mk]
      map_add' t t' := by
        ext; simp only [LinearMap.add_apply, map_add, LinearMap.coe_mk, AddHom.coe_mk] }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `φ = φ₀ - φ₁ : V(M) → V(M^(p))` as a morphism of group functors (`φ₀` by its transpose `ψ`).
See more: milne-adt, p. 271, prose, unnumbered.
Catalogue: nt-con-the-complex-v-n-d. -/
def vectorGroupPhiNatTrans (ψ : Module.Dual R M →ₛₗ[frobenius R p] Module.Dual R M) :
    vectorGroup R M ⟶ vectorGroupFrobeniusTwist R M p where
  app B := AddCommGrpCat.ofHom (vectorGroupPhi R M p ψ B)
  naturality B B' f := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (t : Module.Dual R M →ₗ[R] B) =>
    LinearMap.ext fun y => by
    change f.hom (t (ψ y)) - f.hom (t y) ^ p = f.hom (t (ψ y) - t y ^ p)
    rw [map_sub, map_pow])

end Module

section TangentVectors

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [HopfAlgebra R A]

/-- The functional `a ↦ y [a - ε(a)]` on `A` of a tangent vector `y : ω_N → R` at the zero section
satisfies the Leibniz rule.  Definition obligation of `HopfAlgebra.tangentPMap`. -/
lemma HopfAlgebra.comp_proj_mul (y : Module.Dual R (Bialgebra.CotangentSpace R A)) (a b : A) :
    y (Bialgebra.CotangentSpace.proj R A (a * b)) =
      Coalgebra.counit (R := R) a * y (Bialgebra.CotangentSpace.proj R A b) +
        Coalgebra.counit (R := R) b * y (Bialgebra.CotangentSpace.proj R A a) := by
  have h (c : A) : c - algebraMap R A (Coalgebra.counit c) ∈ Bialgebra.augmentationIdeal R A := by
    simp only [Bialgebra.augmentationIdeal, RingHom.mem_ker, map_sub,
      Bialgebra.counitAlgHom_apply, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply, sub_self]
  have e : Bialgebra.CotangentSpace.proj R A (a * b) =
      Coalgebra.counit (R := R) a • Bialgebra.CotangentSpace.proj R A b +
        Coalgebra.counit (R := R) b • Bialgebra.CotangentSpace.proj R A a := by
    simp only [Bialgebra.CotangentSpace.proj, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← algebraMap_smul A (Coalgebra.counit (R := R) a),
      ← algebraMap_smul A (Coalgebra.counit (R := R) b), ← map_smul, ← map_smul, ← map_add,
      Bialgebra.CotangentSpace.mk, Ideal.toCotangent_eq, pow_two]
    convert Ideal.mul_mem_mul (h a) (h b) using 1
    simp only [Submodule.coe_add, SetLike.val_smul, smul_eq_mul, Bialgebra.counit_mul, map_mul]
    ring
  rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The `p`-map `ω_N^∨ → ω_N^∨` of a commutative group scheme `N = Spec A` in characteristic `p`.  A
tangent vector `y` at the zero section is the functional `a ↦ y [a - ε(a)]` on `A`, and it goes to
its `p`-th power for the convolution product of functionals.  This is the tangent map of the
Verschiebung `N^(p) → N`, the transpose of the map `φ₀ : ω_N → ω_N^(p)` which the Verschiebung
induces.
See more: milne-adt, p. 271, prose, unnumbered.
Catalogue: nt-con-the-complex-v-n-d. -/
def HopfAlgebra.tangentPMap [Coalgebra.IsCocomm R A] (p : ℕ) [Fact p.Prime] [CharP R p] :
    Module.Dual R (Bialgebra.CotangentSpace R A) →ₛₗ[frobenius R p]
      Module.Dual R (Bialgebra.CotangentSpace R A) where
  toFun y := Ideal.Cotangent.lift ((WithConv.toConv (y ∘ₗ Bialgebra.CotangentSpace.proj R A) ^
    p).ofConv ∘ₗ (Bialgebra.augmentationIdeal R A).subtype.restrictScalars R) fun a b =>
      (Bialgebra.TangentPower.isTangent_pow (A := A) p
        (f := WithConv.toConv (y ∘ₗ Bialgebra.CotangentSpace.proj R A))
        (HopfAlgebra.comp_proj_mul R A y) a b).trans <| by
        rw [show Coalgebra.counit (R := R) (a : A) = 0 from a.2,
          show Coalgebra.counit (R := R) (b : A) = 0 from b.2, zero_mul, zero_mul, add_zero]
  map_add' y z := by
    have hp : (p : WithConv (A →ₗ[R] R)) = 0 := by
      rw [← map_natCast (algebraMap R _), CharP.cast_eq_zero, map_zero]
    refine LinearMap.ext fun x => ?_
    obtain ⟨a, rfl⟩ := Ideal.toCotangent_surjective _ x
    have h := add_pow_prime_eq (Fact.out : p.Prime)
      (WithConv.toConv (y ∘ₗ Bialgebra.CotangentSpace.proj R A))
      (WithConv.toConv (z ∘ₗ Bialgebra.CotangentSpace.proj R A))
    rw [hp, zero_mul, zero_mul, zero_mul, add_zero] at h
    exact congrArg (fun f : WithConv (A →ₗ[R] R) => f a) h
  map_smul' r y := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨a, rfl⟩ := Ideal.toCotangent_surjective _ x
    exact congrArg (fun f : WithConv (A →ₗ[R] R) => f a)
      (smul_pow r (WithConv.toConv (y ∘ₗ Bialgebra.CotangentSpace.proj R A)) p)

end TangentVectors

/-- `V^•(N^D) = (ω_N →φ→ ω_N^(p))` in degrees `0` and `1`, a complex of group functors on
commutative `R`-algebras, for a commutative group scheme `N = Spec A` in characteristic `p`;
`ω_N = I/I²`, `φ = φ₀ - φ₁`, where `φ₀` is induced by the Verschiebung (given by its transpose
`HopfAlgebra.tangentPMap`) and `φ₁` is the relative Frobenius.
See more: milne-adt, p. 271, prose, unnumbered.
Catalogue: nt-con-the-complex-v-n-d. -/
def HopfAlgebra.vComplex (R : Type u) [CommRing R] (A : Type u) [CommRing A] [HopfAlgebra R A]
    [Coalgebra.IsCocomm R A] (p : ℕ) [Fact p.Prime] [CharP R p] :
    CochainComplex (CommAlgCat.{u} R ⥤ AddCommGrpCat.{u}) ℤ :=
  HomologicalComplex.double (Module.vectorGroupPhiNatTrans R _ p (HopfAlgebra.tangentPMap R A p))
    (show (ComplexShape.up ℤ).Rel 0 1 from rfl)

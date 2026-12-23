import Canon.AlgebraicGeometry.AbelianVariety.Basic
import Canon.AlgebraicGeometry.AbelianVariety.Endomorphism
import Canon.AlgebraicGeometry.HodgeStructure.Basic
import Canon.AlgebraicGeometry.Shimura.Siegel.HodgeStructure
import Canon.ClassicalLanglands.AbelianVariety.Dual
import Canon.NumberTheory.ClassFieldTheory.SplitPrime
import Canon.StatementNotions.AmpleLineBundle
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct

universe u v

namespace ComplementaryLemmas

open AlgebraicGeometry

/-- The objects of the isogeny category are abelian varieties.
See more: deligne-travaux-de-shimura, 4.2.
Catalogue: nt-def-n-ron-severi-group. -/
instance isAbelianVariety_toOver {K : Type u} [Field K] {R : Type v} [CommRing R]
    (A : IsogenyCategory K R) : IsAbelianVariety A.toOver :=
  have := GeometricallyIntegral.isIntegral_of_subsingleton A.toOver.hom
  { connectedSpace := inferInstance }

section Dual

variable {S : Scheme.{u}}

/-- `g : B^∨ → A^∨` is the transpose `f^∨` of `f : A → B`, for the Poincaré bundles `P` on `A × A^∨`
and `Q` on `B × B^∨`: it sends a sheaf on `B` to its inverse image under `f`, which is to say
`(1 × f^∨)^*P ≅ (f × 1)^*Q` on `A × B^∨`.
See more: deligne-travaux-de-shimura, 4.2.
Catalogue: nt-def-n-ron-severi-group. -/
def IsTranspose {A A' B B' : Over S} (P : (A ⊗ A').left.Modules) (Q : (B ⊗ B').left.Modules)
    (f : A ⟶ B) (g : B' ⟶ A') : Prop :=
  Nonempty ((Scheme.Modules.pullback (A ◁ g).left).obj P ≅
    (Scheme.Modules.pullback (f ▷ B').left).obj Q)

variable {A : Over S} [GrpObj A]

/-- `φ : A → A^∨` is the map `φ_L(a) = t_a^*L ⊗ L⁻¹` of a sheaf `L` on `A`, for the Poincaré bundle
`P` on `A × A^∨`: `(1 × φ_L)^*P ≅ m^*L ⊗ p^*L⁻¹ ⊗ q^*L⁻¹` on `A × A`, `m` the group law and `p`,
`q` the projections. The two inverses are written on the other side.
See more: deligne-travaux-de-shimura, 4.3.
Catalogue: nt-def-n-ron-severi-group. -/
def IsPolarizationHom {A' : Over S} (P : (A ⊗ A').left.Modules) (L : A.left.Modules)
    (φ : A ⟶ A') : Prop :=
  Nonempty ((Scheme.Modules.pullback μ[A].left).obj L ≅
    Scheme.Modules.tensorObj ((Scheme.Modules.pullback (A ◁ φ).left).obj P)
      (Scheme.Modules.tensorObj ((Scheme.Modules.pullback (fst A A).left).obj L)
        ((Scheme.Modules.pullback (snd A A).left).obj L)))

variable {T : Over S}

/-- The translation `t_x : (a, s) ↦ (a + x(s), s)` of `A × T` by a point `x` of `A` over `T`.
See more: deligne-travaux-de-shimura, 4.5.
Catalogue: nt-def-riemann-form-polarization-form-of-a-polarized-abelian-variet. -/
noncomputable def translation (x : T ⟶ A) : A ⊗ T ⟶ A ⊗ T :=
  lift (fst A T * (snd A T ≫ x)) (snd A T)

/-- The value `e_n(x, L) = ζ` of the Weil pairing at a point `x` of order `n` and a sheaf `L` whose
inverse image `[n]^*L` under multiplication by `n` is trivial. As `[n] ∘ t_x = [n]`, the translate
`g ∘ t_x` of a trivialisation `g` of `[n]^*L` is again one, and `ζ = g/(g ∘ t_x)`.
See more: deligne-travaux-de-shimura, 4.5.
Original citation: Milne (2008), Abelian Varieties, §16.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), (11.11), (11.13);
Morel, Shimura varieties, arXiv:2310.16184, Remark 1.31; Genestier, Ngô, Lectures on Shimura
varieties.
Catalogue: nt-def-riemann-form-polarization-form-of-a-polarized-abelian-variet. -/
def IsWeilValue (L : (A ⊗ T).left.Modules) (n : ℕ) (x : T ⟶ A) (ζ : Γ(T.left, ⊤)) : Prop :=
  ∃ (h : (translation x).left ≫ ((𝟙 A ^ n) ▷ T).left = ((𝟙 A ^ n) ▷ T).left)
    (g : (Scheme.Modules.pullback ((𝟙 A ^ n) ▷ T).left).obj L ≅
      SheafOfModules.unit (A ⊗ T).left.ringCatSheaf),
    let g' : (Scheme.Modules.pullback ((𝟙 A ^ n) ▷ T).left).obj L ≅
        SheafOfModules.unit (A ⊗ T).left.ringCatSheaf :=
      ((Scheme.Modules.pullbackCongr h).app L).symm ≪≫
        ((Scheme.Modules.pullbackComp _ _).app L).symm ≪≫
          (Scheme.Modules.pullback (translation x).left).mapIso g ≪≫
            Scheme.Modules.pullbackUnitIso (translation x).left
    Scheme.Modules.Hom.app (g'.inv ≫ g.hom) ⊤ (1 : Γ((A ⊗ T).left, ⊤)) = (snd A T).left.appTop ζ

end Dual

/-- `𝔸_f(1) = Ẑ(1) ⊗ ℚ`, with `Ẑ(1) = lim μ_n(Kᵃ)`.
See more: deligne-travaux-de-shimura, 4.5.
Catalogue: nt-def-riemann-form-polarization-form-of-a-polarized-abelian-variet. -/
abbrev AdelicTwist (K : Type u) [Field K] : Type u :=
  ℚ ⊗[ℤ] Additive (rootsOfUnityLimit (AlgebraicClosure K))

section Homology

/-- The rational Hodge structure `V ⊗ ℚ` of an integral Hodge structure `V`: the same subspaces
`V^{p,q}` of `V ⊗ ℂ = (V ⊗ ℚ) ⊗ ℂ`.
See more: deligne-travaux-de-shimura, 4.6.
Catalogue: nt-def-hodge-structure-of-an-abelian-variety. -/
noncomputable def rationalHodgeStructure {V : Type*} [AddCommGroup V] (h : HodgeStructure ℤ V) :
    HodgeStructure ℚ (ℚ ⊗[ℤ] V) :=
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℂ ℂ V
  have he (x) : e (TensorProduct.complexConj ℚ (ℚ ⊗[ℤ] V) x) =
      TensorProduct.complexConj ℤ V (e x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul z w =>
      induction w using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
      | tmul q v =>
        change (q • starRingEnd ℂ z) ⊗ₜ[ℤ] v = starRingEnd ℂ (q • z) ⊗ₜ[ℤ] v
        rw [map_rat_smul (starRingEnd ℂ)]
  { component := fun pq => (h.component pq).comap e.toLinearMap
    isInternal := by
      have hi := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 h.isInternal
      let o := (Submodule.orderIsoMapComap e).symm
      refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
        ⟨(iSupIndep_map_orderIso_iff o).2 hi.1, ?_⟩
      exact (o.map_iSup _).symm.trans ((congrArg o hi.2).trans o.map_top)
    conj_mem := fun p q x hx => by
      rw [Submodule.mem_comap] at hx ⊢
      exact he x ▸ h.conj_mem p q _ hx }

variable {A : Over (Spec (.of ℂ))} [GrpObj A] [IsCommMonObj A] [IsAbelianVariety A]
  (E : ExponentialUniformization A)

/-- `H₁(A, ℤ) → T_f A`, `λ ↦ (exp(λ/n))_n`, where `H₁(A, ℤ)` is the kernel of `exp : Lie(A) → A(ℂ)`.
See more: deligne-travaux-de-shimura, 4.1.
Catalogue: nt-def-hodge-structure-of-an-abelian-variety. -/
noncomputable def periodTateMap : E.torus.L →+ Additive (adelicTateModule A) :=
  let x (n : ℕ+) (w : E.Lie) : geometricPointOver ℂ ⟶ A :=
    toUnit (geometricPointOver ℂ) ≫ (E.exp ((n : ℂ)⁻¹ • w)).toMul
  have hx (w : E.Lie) (m n : ℕ+) : x (m * n) w ^ (n : ℕ) = x m w := by
    simp only [x]
    rw [← MonObj.comp_pow, ← toMul_nsmul, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      PNat.mul_coe, Nat.cast_mul, mul_inv, mul_left_comm,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 n.ne_zero), _root_.mul_one]
  have hx' (w : E.Lie) (hw : E.exp w = 0) : x 1 w = 1 := by
    simp only [x]
    rw [PNat.one_coe, Nat.cast_one, inv_one, one_smul, hw, toMul_zero, MonObj.comp_one]
  have hadd (n : ℕ+) (v w : E.Lie) : x n (v + w) = x n v * x n w := by
    simp only [x]
    rw [smul_add, map_add, toMul_add, MonObj.comp_mul]
  AddMonoidHom.mk' (fun v => .ofMul ⟨fun n => x n v.1, hx' v.1 v.2, hx v.1⟩) fun v w =>
    congrArg Additive.ofMul (Subtype.ext (funext fun n => hadd n v.1 w.1))

end Homology

end ComplementaryLemmas

namespace AlgebraicGeometry

variable {K : Type u} [Field K]

/-- A Néron–Severi datum of an abelian variety `A`: the dual `A^∨ = Pic⁰(A)` with its Poincaré
bundle, the group `NS(A) = Pic(A)/Pic⁰(A)` of classes of invertible sheaves with law the tensor
product, the map `L ↦ φ_L`, `φ_L(a) = t_a^*L ⊗ L⁻¹`, and the transpose on `End⁰(A)`. It is
determined by `A` up to isomorphism.
See more: deligne-travaux-de-shimura, 4.3.
Catalogue: nt-def-n-ron-severi-group. -/
structure NeronSeveri (A : IsogenyCategory K ℚ) where
  /-- The dual abelian variety `A^∨ = Pic⁰(A)`. -/ dual : IsogenyCategory K ℚ
  /-- The Poincaré bundle on `A × A^∨`. -/ poincare : RigidifiedLineBundle η[A.toOver] dual.toOver
  /-- `A^∨` with the Poincaré bundle is the dual of `A`. -/
  isDual : IsDualAbelianVariety A.toOver dual.toOver poincare
  /-- The law of `A^∨` is the tensor product of sheaves. -/ isTensorLaw : poincare.IsTensorLaw
  /-- The group `NS(A)`. -/ carrier : Type u
  /-- The group law of `NS(A)`. -/ [addCommGroup : AddCommGroup carrier]
  /-- The class in `NS(A)` of an invertible sheaf on `A`. -/
  classOf : A.toOver.left.Pic → carrier
  /-- Every class in `NS(A)` is that of an invertible sheaf. -/
  classOf_surjective : Function.Surjective classOf
  /-- The law of `NS(A)` is the tensor product of invertible sheaves. -/
  classOf_tensorObj (L M : A.toOver.left.Modules) (hL : L.IsInvertible) (hM : M.IsInvertible)
    (hLM : (Scheme.Modules.tensorObj L M).IsInvertible) :
    classOf (.mk _ hLM) = classOf (.mk L hL) + classOf (.mk M hM)
  /-- `L ↦ φ_L`, a homomorphism `NS(A) → Hom(A, A^∨)`. -/
  toHom : carrier →+ HomGroup A.toOver dual.toOver
  /-- `φ_L(a) = t_a^*L ⊗ L⁻¹`. -/
  isPolarizationHom (L : A.toOver.left.Modules) (hL : L.IsInvertible) :
    ComplementaryLemmas.IsPolarizationHom poincare.bundle.1 L (toHom (classOf (.mk L hL))).hom
  /-- Only the sheaves in `Pic⁰(A)`, those with `φ_L = 0`, have class zero. -/
  toHom_injective : Function.Injective toHom
  /-- `φ_L` is an isogeny for `L` ample: invertible up to isogeny. -/
  isIso_toHom (L : A.toOver.left.Modules) (hL : L.IsInvertible) : StatementNotions.IsAmple L →
    IsIso (X := A) (Y := dual) ((1 : ℚ) ⊗ₜ[ℤ] toHom (classOf (.mk L hL)))
  /-- The transpose `u ↦ u^∨ : End⁰(A) → End⁰(A^∨)`, an anti-homomorphism of `ℚ`-algebras. -/
  dualEnd : End A →ₐ[ℚ] (End dual)ᵐᵒᵖ
  /-- For an endomorphism `u` of `A` the transpose `u^∨` is the inverse image of sheaves. -/
  exists_isTranspose (u : HomGroup A.toOver A.toOver) : ∃ v : HomGroup dual.toOver dual.toOver,
    ComplementaryLemmas.IsTranspose poincare.bundle.1 poincare.bundle.1 u.hom v.hom ∧
      (dualEnd ((1 : ℚ) ⊗ₜ[ℤ] u)).unop = (1 : ℚ) ⊗ₜ[ℤ] v

/-- The group law of `NS(A)`.
See more: deligne-travaux-de-shimura, 4.3.
Catalogue: nt-def-n-ron-severi-group. -/
instance _root_.ComplementaryLemmas.addCommGroup_neronSeveri {A : IsogenyCategory K ℚ}
    (N : NeronSeveri A) : AddCommGroup N.carrier :=
  N.addCommGroup

/-- `V(f) : V_f A → V_f B` induced by a homomorphism `f : A → B`, additive in `f`.
See more: deligne-travaux-de-shimura, 4.5.
Catalogue: nt-def-riemann-form-polarization-form-of-a-polarized-abelian-variet. -/
noncomputable def HomGroup.tateMap {A B : Over (Spec (.of K))} [GrpObj A] [GrpObj B]
    [IsCommMonObj A] [IsCommMonObj B] :
    HomGroup A B →+ (rationalAdelicTateModule A →ₗ[ℚ] rationalAdelicTateModule B) :=
  AddMonoidHom.mk' (fun f => rationalAdelicTateModule.map
      (adelicTateModule.map (IsMonHom.monoidHom f.hom (geometricPointOver K)))) fun f g => by
    simp only [rationalAdelicTateModule.map, ← LinearMap.baseChange_add]
    congr 1
    exact LinearMap.ext fun x => Additive.toMul.injective (Subtype.ext (funext fun m =>
      MonObj.comp_mul ((Additive.toMul x).1 m) f.hom g.hom))

/-- `V(u) : V_f A → V_f B` of a morphism `u = Σ qᵢ ⊗ fᵢ ∈ Hom⁰(A, B)` of the isogeny category,
`Σ qᵢ V(fᵢ)`: the extension of `f ↦ V(f)` to `ℚ ⊗ Hom(A, B)`.
See more: deligne-travaux-de-shimura, 4.5.
Catalogue: nt-def-riemann-form-polarization-form-of-a-polarized-abelian-variet. -/
noncomputable def IsogenyCategory.tateMap {A B : IsogenyCategory K ℚ} :
    (A ⟶ B) →+ (rationalAdelicTateModule A.toOver →ₗ[ℚ] rationalAdelicTateModule B.toOver) :=
  TensorProduct.liftAddHom
    { toFun := fun r => (DistribSMul.toAddMonoidHom _ r).comp HomGroup.tateMap
      map_zero' := AddMonoidHom.ext fun f => zero_smul ℚ _
      map_add' := fun r s => AddMonoidHom.ext fun f => add_smul r s _ }
    (fun z r f => by
      change (z • r) • HomGroup.tateMap f = r • HomGroup.tateMap (z • f)
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ z r,
        ← Int.cast_smul_eq_zsmul ℚ z (HomGroup.tateMap f), smul_eq_mul, smul_smul, mul_comm])

namespace NeronSeveri

variable {A : IsogenyCategory K ℚ} (N : NeronSeveri A)

/-- `NS(A) ⊗ ℚ → Hom⁰(A, A^∨)`, `p ↦ p'`, the `ℚ`-linear extension of `L ↦ φ_L`.
See more: deligne-travaux-de-shimura, 4.3.
Catalogue: nt-def-polarization-of-an-abelian-variety. -/
noncomputable def homQ : ℚ ⊗[ℤ] N.carrier →ₗ[ℚ] (A ⟶ N.dual) :=
  N.toHom.toIntLinearMap.baseChange ℚ

/-- The ample classes: those of the ample invertible sheaves, of which a positive multiple is
defined by a projective embedding of `A`.
See more: deligne-travaux-de-shimura, 4.3.
Catalogue: nt-def-polarization-of-an-abelian-variety. -/
def ample : Set N.carrier :=
  {x | ∃ (L : A.toOver.left.Modules) (hL : L.IsInvertible),
    StatementNotions.IsAmple L ∧ N.classOf (.mk L hL) = x}

/-- An effective polarization: a class `L ∈ NS(A)` some positive multiple of which is ample,
equivalently (a multiple of an ample class being very ample) the class of a projective embedding.
See more: deligne-travaux-de-shimura, 4.3.
Catalogue: nt-def-polarization-of-an-abelian-variety. -/
def IsEffectivePolarization (L : N.carrier) : Prop := ∃ n : ℕ, 0 < n ∧ n • L ∈ N.ample

/-- A polarization: `p ∈ NS(A) ⊗ ℚ` some positive multiple of which is the class of a projective
embedding, `n p = 1 ⊗ L` with `n > 0` and `L` ample.
See more: deligne-travaux-de-shimura, 4.3.
Catalogue: nt-def-polarization-of-an-abelian-variety. -/
def IsPolarization (p : ℚ ⊗[ℤ] N.carrier) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ L ∈ N.ample, n • p = (1 : ℚ) ⊗ₜ L

/-- Polarizations are equivalent when they differ by a positive rational factor.
See more: deligne-travaux-de-shimura, 4.3.
Catalogue: nt-def-homogeneous-polarization. -/
def homogeneousSetoid : Setoid {p // N.IsPolarization p} where
  r p p' := ∃ q : ℚ, 0 < q ∧ p'.1 = q • p.1
  iseqv := ⟨fun p => ⟨1, one_pos, (one_smul ℚ _).symm⟩,
    fun ⟨q, hq, h⟩ => ⟨q⁻¹, inv_pos.2 hq, by rw [h, smul_smul, inv_mul_cancel₀ hq.ne', one_smul]⟩,
    fun ⟨q, hq, h⟩ ⟨q', hq', h'⟩ => ⟨q' * q, mul_pos hq' hq, by rw [h', h, smul_smul]⟩⟩

/-- A homogeneous polarization: a polarization up to `ℚ_{>0}^×`, the class `p^*` of `p`.
See more: deligne-travaux-de-shimura, 4.3.
Catalogue: nt-def-homogeneous-polarization. -/
def HomogeneousPolarization : Type u := Quotient N.homogeneousSetoid

/-- The Rosati involution `u ↦ u† = λ⁻¹ ∘ u^∨ ∘ λ` on `End⁰(A)` of an isogeny `λ : A → A^∨`.
See more: deligne-travaux-de-shimura, 4.4.
Original citation: Milne (2008), Abelian Varieties, §14.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), (12.23);
Genestier, Ngô, Lectures on Shimura varieties.
See more: milne-intro-shimura-varieties, p. 124, unnumbered (inside the proof of Proposition 14.10).
Catalogue: nt-def-rosati-involution. -/
noncomputable def rosatiOf (l : A ⟶ N.dual) [IsIso l] (u : End A) : End A :=
  l ≫ (N.dualEnd u).unop ≫ inv l

/-- For a polarization `p` the homomorphism up to isogeny `p' : A → A^∨` is invertible.
See more: deligne-travaux-de-shimura, 4.3.
Catalogue: nt-def-polarization-of-an-abelian-variety. -/
theorem _root_.ComplementaryLemmas.isIso_homQ {p : ℚ ⊗[ℤ] N.carrier} (hp : N.IsPolarization p) :
    IsIso (N.homQ p) := by
  obtain ⟨n, hn, _, ⟨L, hL, hL', rfl⟩, h⟩ := hp
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have := N.isIso_toHom L hL hL'
  let f : A ⟶ N.dual := (1 : ℚ) ⊗ₜ[ℤ] N.toHom (N.classOf (.mk L hL))
  have e₀ : N.homQ ((1 : ℚ) ⊗ₜ N.classOf (.mk L hL)) = f := LinearMap.baseChange_tmul _ _ _
  have e : N.homQ p = (n : ℚ)⁻¹ • f := by
    rw [← e₀, ← h, ← Nat.cast_smul_eq_nsmul ℚ, map_smul, smul_smul, inv_mul_cancel₀ hn', one_smul]
  rw [e]
  exact ⟨(n : ℚ) • inv f, by rw [Linear.smul_comp, Linear.comp_smul, smul_smul,
    inv_mul_cancel₀ hn', one_smul, IsIso.hom_inv_id], by rw [Linear.smul_comp, Linear.comp_smul,
    smul_smul, mul_inv_cancel₀ hn', one_smul, IsIso.inv_hom_id]⟩

/-- The Rosati involution `u ↦ u† = p'⁻¹ ∘ u^∨ ∘ p'` of a polarization `p`.
See more: deligne-travaux-de-shimura, 4.4.
Original citation: Milne (2008), Abelian Varieties, §14.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), (12.23);
Genestier, Ngô, Lectures on Shimura varieties.
See more: milne-intro-shimura-varieties, p. 124, unnumbered (inside the proof of Proposition 14.10).
Catalogue: nt-def-rosati-involution. -/
noncomputable def rosati {p : ℚ ⊗[ℤ] N.carrier} (hp : N.IsPolarization p) (u : End A) : End A :=
  haveI := ComplementaryLemmas.isIso_homQ N hp
  N.rosatiOf (N.homQ p) u

/-- `λ : A → A^∨` is compatible with `ρ : F → End⁰(A)`: `λ ∘ ρ(f) = ρ(f)^∨ ∘ λ` for all `f`.
See more: deligne-travaux-de-shimura, 4.4.
Catalogue: nt-con-f-equivariant-n-ron-severi-classes-ns-rho-a. -/
def IsRhoCompatible {F : Type*} [CommRing F] (ρ : F →+* End A) (l : A ⟶ N.dual) : Prop :=
  ∀ f, ρ f ≫ l = l ≫ (N.dualEnd (ρ f)).unop

/-- `NS^ρ(A)`: the classes `L` with `φ_L ∘ ρ(f) = ρ(f)^∨ ∘ φ_L` for all `f ∈ F`.
See more: deligne-travaux-de-shimura, 4.4.
Catalogue: nt-con-f-equivariant-n-ron-severi-classes-ns-rho-a. -/
def rhoSubgroup {F : Type*} [CommRing F] (ρ : F →+* End A) : AddSubgroup N.carrier where
  carrier := {L | N.IsRhoCompatible ρ (N.homQ ((1 : ℚ) ⊗ₜ L))}
  zero_mem' f := by simp only [TensorProduct.tmul_zero, map_zero, Limits.comp_zero,
    Limits.zero_comp]
  add_mem' {a b} ha hb f := by
    simp only [TensorProduct.tmul_add, map_add, Preadditive.comp_add,
      Preadditive.add_comp, ha f, hb f]
  neg_mem' {a} ha f := by
    simp only [TensorProduct.tmul_neg, map_neg, Preadditive.comp_neg,
      Preadditive.neg_comp, ha f]

/-- Polarizations in `NS^ρ(A) ⊗ ℚ` are equivalent when `p'' = p' ∘ ρ(f)` for a totally positive
unit `f` of the totally real field `F` (every embedding `F → ℝ` sends `f` to a positive number).
See more: deligne-travaux-de-shimura, 4.4.
Catalogue: nt-def-weak-polarization. -/
def weakSetoid {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (ρ : F →+* End A) : Setoid {p // N.IsPolarization p ∧ N.IsRhoCompatible ρ (N.homQ p)} where
  r p p' := ∃ f : Fˣ, (∀ σ : F →+* ℝ, 0 < σ f) ∧ N.homQ p'.1 = ρ f ≫ N.homQ p.1
  iseqv := ⟨fun p => ⟨1, fun σ => by simp only [Units.val_one, map_one, zero_lt_one],
    by simp only [Units.val_one, map_one, End.one_def, Category.id_comp]⟩, fun ⟨f, hf, h⟩ => ⟨f⁻¹,
    fun σ => by nlinarith [hf σ, (by rw [← map_mul, Units.inv_mul, map_one] :
      σ ↑f⁻¹ * σ ↑f = 1)], by rw [h, ← Category.assoc, ← End.mul_def, ← map_mul, Units.mul_inv,
      map_one, End.one_def, Category.id_comp]⟩, fun ⟨f, hf, h⟩ ⟨g, hg, h'⟩ => ⟨f * g,
    fun σ => by rw [Units.val_mul, map_mul]; exact mul_pos (hf σ) (hg σ),
    by rw [h', h, ← Category.assoc, ← End.mul_def, ← map_mul, Units.val_mul]⟩⟩

/-- A weak polarization relative to `ρ : F → End⁰(A)`, `F` a totally real field: a polarization
in `NS^ρ(A) ⊗ ℚ` up to totally positive units of `F`, the class `F^#_{>0} p`.
See more: deligne-travaux-de-shimura, 4.4.
Catalogue: nt-def-weak-polarization. -/
def WeakPolarization {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (ρ : F →+* End A) : Type u :=
  Quotient (N.weakSetoid ρ)

/-- The Weil pairing of `A`: the `ℚ`-bilinear pairing `⟨x, y⟩ : V_f A × V_f A^∨ → 𝔸_f(1)` given on
`T_f A × T_f A^∨` by the pairings `e_n(x_n, y_n)` of the points of order `n`. There is at most one.
See more: deligne-travaux-de-shimura, 4.5.
Catalogue: nt-def-riemann-form-polarization-form-of-a-polarized-abelian-variet. -/
structure WeilPairing where
  /-- The pairing `⟨x, y⟩`. -/
  toLinearMap : rationalAdelicTateModule A.toOver →ₗ[ℚ] rationalAdelicTateModule N.dual.toOver →ₗ[ℚ]
    ComplementaryLemmas.AdelicTwist K
  /-- `⟨x, y⟩ = (e_n(x_n, y_n))_n` for `x ∈ T_f A` and `y ∈ T_f A^∨`. -/
  exists_isWeilValue (x : adelicTateModule A.toOver) (y : adelicTateModule N.dual.toOver) :
    ∃ ζ : rootsOfUnityLimit (AlgebraicClosure K),
      toLinearMap ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul x) ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul y) =
        (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul ζ ∧
      ∀ n : ℕ+, ComplementaryLemmas.IsWeilValue (N.poincare.pullback (y.1 n)).bundle.1 n (x.1 n)
        ((Scheme.ΓSpecIso (.of (AlgebraicClosure K))).inv (ζ.1 n : AlgebraicClosure K))

/-- The polarization form `ψ_p(x, y) = ⟨x, p'(y)⟩` on `V_f A` of `p ∈ NS(A) ⊗ ℚ`, with values in
`𝔸_f(1)`: `⟨ , ⟩` is the Weil pairing and `p' : A → A^∨` the homomorphism up to isogeny of `p`.
See more: deligne-travaux-de-shimura, 4.5.
Catalogue: nt-def-riemann-form-polarization-form-of-a-polarized-abelian-variet. -/
noncomputable def polarizationForm (e : N.WeilPairing) (p : ℚ ⊗[ℤ] N.carrier) :
    rationalAdelicTateModule A.toOver →ₗ[ℚ] rationalAdelicTateModule A.toOver →ₗ[ℚ]
      ComplementaryLemmas.AdelicTwist K :=
  e.toLinearMap.compl₂ (IsogenyCategory.tateMap (N.homQ p))

end NeronSeveri

/-- The Hodge structure of `H₁(A, ℚ)` of a complex abelian variety `A`: `H₁(A, ℤ)` is the kernel of
the exponential map `exp : Lie(A) → A(ℂ)`, and `End⁰(A)` acts on `H₁(A, ℚ)`, compatibly with its
action on `V_f A` and by morphisms of Hodge structures. It is determined by `A` up to isomorphism.
See more: deligne-travaux-de-shimura, 4.6.
Catalogue: nt-def-hodge-structure-of-an-abelian-variety. -/
structure IsogenyCategory.HodgeStructureH1 (A : IsogenyCategory ℂ ℚ) where
  /-- The exponential map `exp : Lie(A) → A(ℂ)`. -/
  uniformization : ExponentialUniformization A.toOver
  /-- The action `u ↦ H₁(u)` of `End⁰(A)` on `H₁(A, ℚ)`. -/
  endAction : End A →ₐ[ℚ] Module.End ℚ (ℚ ⊗[ℤ] uniformization.torus.L)
  /-- `c ∘ H₁(u) = V(u) ∘ c` for the comparison `c : H₁(A, ℚ) → V_f A`. -/
  comparison_endAction (u : End A) (h : ℚ ⊗[ℤ] uniformization.torus.L) :
    (ComplementaryLemmas.periodTateMap uniformization).toIntLinearMap.baseChange ℚ (endAction u h) =
      IsogenyCategory.tateMap u
        ((ComplementaryLemmas.periodTateMap uniformization).toIntLinearMap.baseChange ℚ h)
  /-- `H₁(u)` is a morphism of Hodge structures. -/
  map_component_endAction (u : End A) :
    ∀ pq x, x ∈ (ComplementaryLemmas.rationalHodgeStructure
        uniformization.torus.hodgeStructureH1).component pq →
      (endAction u).baseChange ℂ x ∈ (ComplementaryLemmas.rationalHodgeStructure
        uniformization.torus.hodgeStructureH1).component pq

namespace IsogenyCategory.HodgeStructureH1

variable {A : IsogenyCategory ℂ ℚ} (d : A.HodgeStructureH1)

/-- `H₁(A, ℚ) = H₁(A, ℤ) ⊗ ℚ`, with `H₁(A, ℤ) ⊆ Lie(A)` the kernel of the exponential map.
See more: deligne-travaux-de-shimura, 4.6.
Catalogue: nt-def-hodge-structure-of-an-abelian-variety. -/
abbrev H1 : Type := ℚ ⊗[ℤ] d.uniformization.torus.L

/-- The Hodge structure of `H₁(A, ℚ)`, of type `{(-1, 0), (0, -1)}`: `F⁰ = H^{0,-1}` is the kernel
of the map `H₁(A, ℚ) ⊗ ℂ → Lie(A)`.
See more: deligne-travaux-de-shimura, 4.6.
Catalogue: nt-def-hodge-structure-of-an-abelian-variety. -/
noncomputable def hodge : HodgeStructure ℚ d.H1 :=
  ComplementaryLemmas.rationalHodgeStructure d.uniformization.torus.hodgeStructureH1

/-- The comparison `c : H₁(A, ℚ) → V_f A`, which identifies `V_f A` with `H₁(A, ℚ) ⊗ 𝔸_f`.
See more: deligne-travaux-de-shimura, 4.1.
Catalogue: nt-def-hodge-structure-of-an-abelian-variety. -/
noncomputable def comparison : d.H1 →ₗ[ℚ] rationalAdelicTateModule A.toOver :=
  (ComplementaryLemmas.periodTateMap d.uniformization).toIntLinearMap.baseChange ℚ

end IsogenyCategory.HodgeStructureH1

end AlgebraicGeometry

import Canon.AlgebraicGeometry.Variety.TangentSheaf
import Canon.AlgebraicGeometry.Modules.SheafCategory
import Canon.AlgebraicGeometry.DModule.Basic
import Canon.AlgebraicGeometry.DModule.TwistedLineBundle
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Module.Presentation.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic

noncomputable section

open CategoryTheory TensorProduct

universe u

namespace Derivation

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]

/-- `k` acts on `A`-valued alternating `A`-multilinear forms through `A`, so that `D_{ω_X}`
(`Module.diffOp`) is defined on them.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, p. 9, prose.
Catalogue: rt-con-map-t-x-d-x-induced-isomorphism-d-x-d-x. -/
instance (n : ℕ) : IsScalarTower k A (Derivation k A A [⋀^Fin n]→ₗ[A] A) :=
  ⟨fun c a ω => AlternatingMap.ext fun η => smul_assoc c a (ω η)⟩

/-- `λ(ξ) = -L_ξ ∈ D_{ω_X}`: on alternating `A`-multilinear `n`-forms `ω` on vector fields
(`ω_X` for `n = dim X`), `(λ(ξ)ω)(η) = -(ξ(ω η) - ∑ᵢ ω(η₁, …, [ξ, ηᵢ], …, ηₙ))`, that is
`-Derivation.lieDerivative ξ ω`, which is again alternating and multilinear; `λ(ξ)` has order `≤ 1`
(`[λ(ξ), a] = -(ξ a)`). `λ : T_X → D_{ω_X}` extends to `D_X ≅ D°_{ω_X}`
(`diffOp k A →ₐ[k] (Module.diffOp k A ω)ᵐᵒᵖ`).
See more: Miličić, *Localization and representation theory of reductive Lie groups*, p. 9, prose.
Catalogue: rt-con-map-t-x-d-x-induced-isomorphism-d-x-d-x. -/
def negLieDerivative (ξ : Derivation k A A) (n : ℕ) :
    Module.diffOp k A (Derivation k A A [⋀^Fin n]→ₗ[A] A) :=
  have lie_smul (x : Derivation k A A) (c : A) : ⁅ξ, c • x⁆ = c • ⁅ξ, x⁆ + ξ c • x := by
    ext a
    simp only [commutator_apply, smul_apply, add_apply, smul_eq_mul, leibniz]
    ring
  have split (ω : Derivation k A A [⋀^Fin n]→ₗ[A] A) (m : Fin n → Derivation k A A) (j : Fin n)
      (v : Derivation k A A) : ξ.lieDerivative ω (Function.update m j v) =
        ξ (ω (Function.update m j v)) - ω (Function.update m j ⁅ξ, v⁆) -
          ∑ i ∈ Finset.univ.erase j, ω (Function.update (Function.update m i ⁅ξ, m i⁆) j v) := by
    rw [lieDerivative, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self,
      Function.update_idem, sub_add_eq_sub_sub]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
      Function.update_comm (Finset.ne_of_mem_erase hi).symm]
  ⟨{ toFun := fun ω => -({
        toFun := ξ.lieDerivative ω,
        map_update_add' := fun m j x y => by
          obtain rfl : ‹DecidableEq (Fin n)› = instDecidableEqFin n := Subsingleton.elim _ _
          simp only [split, AlternatingMap.map_update_add, lie_add, map_add,
            Finset.sum_add_distrib]
          abel,
        map_update_smul' := fun m j c x => by
          obtain rfl : ‹DecidableEq (Fin n)› = instDecidableEqFin n := Subsingleton.elim _ _
          simp only [split, AlternatingMap.map_update_smul, lie_smul,
            AlternatingMap.map_update_add, smul_eq_mul, leibniz, mul_sub, Finset.mul_sum]
          ring,
        map_eq_zero_of_eq' := fun v i j hv hij => by
          have hswap (w : Derivation k A A) :
              Function.update v j w = Function.update v i w ∘ Equiv.swap i j := by
            rw [Function.update_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_left]
            congr 1
            funext l
            rw [Function.comp_apply, Equiv.swap_apply_def]
            split_ifs with h1 h2
            · rw [h1, hv]
            · rw [h2, hv]
            · rfl
          rw [lieDerivative, ω.map_eq_zero_of_eq v hv hij, map_zero, zero_sub, neg_eq_zero,
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
            Finset.sum_eq_zero fun l hl => ω.map_eq_zero_of_eq _ (i := i) (j := j)
              (by rw [Function.update_of_ne
                  (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)).symm,
                Function.update_of_ne (Finset.ne_of_mem_erase hl).symm, hv]) hij,
            hswap, ω.map_swap _ hij, hv, add_zero, add_neg_cancel] } :
          Derivation k A A [⋀^Fin n]→ₗ[A] A),
      map_add' := fun ω ω' => AlternatingMap.ext fun η => by
        show -(ξ.lieDerivative (ω + ω') η) = -(ξ.lieDerivative ω η) + -(ξ.lieDerivative ω' η)
        simp only [lieDerivative, AlternatingMap.add_apply, map_add, Finset.sum_add_distrib]
        abel,
      map_smul' := fun c ω => AlternatingMap.ext fun η => by
        show -(ξ.lieDerivative (c • ω) η) = c • -(ξ.lieDerivative ω η)
        simp only [lieDerivative, AlternatingMap.smul_apply, map_smul, Finset.smul_sum,
          smul_sub, smul_neg] },
    2, fun a b => (Submodule.mem_bot k).2 <| LinearMap.ext fun ω => AlternatingMap.ext fun η => by
      show -(ξ.lieDerivative (a • b • ω) η) - a • -(ξ.lieDerivative (b • ω) η) -
        b • (-(ξ.lieDerivative (a • ω) η) - a • -(ξ.lieDerivative ω η)) = 0
      simp only [AlternatingMap.smul_apply, lieDerivative, smul_eq_mul, leibniz, ← Finset.mul_sum]
      ring⟩

/-- A vector field `ξ` as a differential operator (of order `≤ 1`): `T_X ⊆ D_X`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §1, unnumbered, prose (before
Theorem 1.2).
Catalogue: rt-def-sheaf-left-ideals-jy-generated-tangent-sheaf-splitting-dy-oy. -/
def toDiffOp (ξ : Derivation k A A) : Algebra.diffOp k A :=
  ⟨ξ, show (ξ : Module.End k A) ∈ Algebra.diffOpAlong (AlgHom.id k A) from
    Submodule.mem_iSup_of_mem 2 <| (Algebra.mem_diffOpOrderLT_succ _ _ _).2 fun b =>
      (Algebra.mem_diffOpOrderLT_succ _ _ _).2 fun c => by
        rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]; ext x
        simp only [Algebra.diffOpCommutator, AlgHom.coe_id, id_eq, LinearMap.sub_apply,
          LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply, coeFn_coe, leibniz,
          smul_eq_mul, add_sub_cancel_left, LinearMap.zero_apply]
        ring⟩

end Derivation

namespace Algebra

variable (k A : Type u) [Field k] [CommRing A] [Algebra k A]

/-- `J_X`: the left ideal of `D_X` generated by the vector fields `T_X`; `D_X = O_X ⊕ J_X`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §1, unnumbered, prose (before
Theorem 1.2).
Catalogue: rt-def-sheaf-left-ideals-jy-generated-tangent-sheaf-splitting-dy-oy. -/
def tangentIdeal : Submodule (diffOp k A) (diffOp k A) :=
  Submodule.span (diffOp k A) (Set.range Derivation.toDiffOp)

variable {k A}

/-- `P ↦ [P, f] = P ∘ f - f ∘ P`, `A`-linear in `P`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 73, prose.
Catalogue: rt-con-symbol-map-gr-d-x. -/
def diffOpAd (f : A) : Module.End A (A →ₗ[k] A) where
  toFun P := diffOpCommutator (AlgHom.id k A) P f
  map_add' P Q := by
    ext x
    simp only [diffOpCommutator, AlgHom.coe_id, id_eq, LinearMap.sub_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.mulLeft_apply, LinearMap.add_apply]
    ring
  map_smul' a P := by
    ext x
    simp only [diffOpCommutator, AlgHom.coe_id, id_eq, LinearMap.sub_apply, LinearMap.coe_comp,
      LinearMap.coe_smul, Function.comp_apply, LinearMap.mulLeft_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, LinearMap.smul_apply]
    ring

variable {n : ℕ}

/-- The symbol `Symb_p(P) = (1/p!) ∑_{w : [p] → [n]} [⋯[P, f_{w₁}], …, f_{wₚ}](1) D_{w₁} ⋯ D_{wₚ}`
in `Sym^p_A(T_X) ⊆ π_*(O_{T*X})` (`= ∑_{|I| = p} a_I ξ^I` for `P = ∑ a_I ∂^I`); char `k = 0`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 73, prose.
Catalogue: rt-con-symbol-map-gr-d-x. -/
def CoordinateSystem.symbol [CharZero k] (c : CoordinateSystem k A n) (p : ℕ) :
    (A →ₗ[k] A) →ₗ[A] SymmetricAlgebra A (Derivation k A A) :=
  algebraMap k A (p.factorial : k)⁻¹ • ∑ w : Fin p → Fin n,
    LinearMap.smulRight (LinearMap.mk ⟨fun P : A →ₗ[k] A => P 1, fun _ _ => rfl⟩ (fun _ _ => rfl) ∘ₗ
        ((List.ofFn fun j => c.coord (w j)).map diffOpAd).prod)
      (List.ofFn fun j => SymmetricAlgebra.ι A _ (c.vectorField (w j))).prod

/-- `Symb : Gr_p D_X = F_p D_X / F_{p-1} D_X → Sym^p_A(T_X)`, `F_p` the operators of order `≤ p`,
`Gr_p` the image of `F_p` in `End_k(A) / F_{p-1}`: `Symb_p` kills `F_{p-1}` (`p` commutators kill
an operator of order `< p`).
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 73, prose.
Catalogue: rt-con-symbol-map-gr-d-x. -/
def CoordinateSystem.symbolGr [CharZero k] (c : CoordinateSystem k A n) (p : ℕ) :
    (diffOpOrderLT (AlgHom.id k A) (p + 1)).map (diffOpOrderLT (AlgHom.id k A) p).mkQ →ₗ[A]
      SymmetricAlgebra A (Derivation k A A) :=
  Submodule.liftQ _ (c.symbol p) (fun P hP => by
    have key (l : List A) : ∀ m, ∀ Q ∈ diffOpOrderLT (AlgHom.id k A) (l.length + m),
        (l.map diffOpAd).prod Q ∈ diffOpOrderLT (AlgHom.id k A) m := by
      induction l with
      | nil =>
        intro m Q hQ
        simpa only [List.map_nil, List.prod_nil, Module.End.one_apply, List.length_nil, zero_add]
          using hQ
      | cons b l ih =>
        intro m Q hQ; rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
        exact (mem_diffOpOrderLT_succ _ _ _).1
          (ih (m + 1) Q (by rwa [List.length_cons, Nat.add_right_comm] at hQ)) b
    simp only [LinearMap.mem_ker, symbol, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ => ?_)
    have h0 := key (List.ofFn fun j => c.coord (w j)) 0 P
      (by simpa only [List.length_ofFn, add_zero] using hP)
    rw [diffOpOrderLT_zero, Submodule.mem_bot] at h0
    rw [h0, LinearMap.zero_apply, zero_smul]) ∘ₗ Submodule.subtype _

variable (k A) in
/-- `O_X` acts on `D_X` by left multiplication: `a • P = a ∘ P`, through `Algebra.diffOpOfFun`
(`a ↦ a • 1 ∈ D_X`); so `D_X` is an `A`-module and `DR_X(D_X)` is defined.
See more: Bernstein, *Algebraic theory of D-modules*, §2.5, unnumbered.
Catalogue: rt-con-de-rham-complex-d-module. -/
instance diffOp.instModuleFun : Module A (diffOp k A) :=
  Module.compHom (diffOp k A) (diffOpOfFun k A).toRingHom

variable (k A) in
/-- The de Rham differential on `Ω^•_{A/k} = ⋀_A Ω_{A/k}`: the `k`-linear `d` with `d a = da` on
`Ω⁰`, `d(a x) = da ∧ x + a dx`, `d(da ∧ x) = -da ∧ dx`, of degree `+1`, with `d ∘ d = 0`.
See more: Bernstein, *Algebraic theory of D-modules*, §2.5, unnumbered.
Catalogue: rt-con-algebraic-de-rham-complex. -/
structure DeRhamDifferential where
  /-- The differential `d` on `⋀_A Ω_{A/k}`. -/
  d : ExteriorAlgebra A Ω[A⁄k] →ₗ[k] ExteriorAlgebra A Ω[A⁄k]
  d_algebraMap (a : A) : d (algebraMap A _ a) = ExteriorAlgebra.ι A (KaehlerDifferential.D k A a)
  d_algebraMap_mul (a : A) (x : ExteriorAlgebra A Ω[A⁄k]) :
    d (algebraMap A _ a * x) = ExteriorAlgebra.ι A (KaehlerDifferential.D k A a) * x +
      algebraMap A _ a * d x
  d_ι_mul (a : A) (x : ExteriorAlgebra A Ω[A⁄k]) :
    d (ExteriorAlgebra.ι A (KaehlerDifferential.D k A a) * x) =
      -(ExteriorAlgebra.ι A (KaehlerDifferential.D k A a) * d x)
  mapsTo (i : ℕ) : ∀ x ∈ ⋀[A]^i Ω[A⁄k], d x ∈ ⋀[A]^(i + 1) Ω[A⁄k]
  d_comp_d : d ∘ₗ d = 0

/-- `DR_X`: `0 → Ω⁰ → Ω¹ → ⋯`, `Ωⁱ = ⋀ⁱ_A Ω_{A/k}` (zero for `i > dim X` when `X` is smooth).
See more: Bernstein, *Algebraic theory of D-modules*, §2.5, unnumbered.
Catalogue: rt-con-algebraic-de-rham-complex. -/
def DeRhamDifferential.complex (δ : DeRhamDifferential k A) : CochainComplex (ModuleCat.{u} k) ℕ :=
  CochainComplex.of (fun i => ModuleCat.of k ((⋀[A]^i Ω[A⁄k]).restrictScalars k))
    (fun i => ModuleCat.ofHom (δ.d.restrict fun x hx => δ.mapsTo i x hx))
    fun _ => ModuleCat.hom_ext <| LinearMap.ext fun x =>
      Subtype.ext (LinearMap.congr_fun δ.d_comp_d x.1)

/-- `DR_X(H)`, `H` a `D_X`-module: `d` on `Ω^•_{A/k} ⊗_A H` with `d(1 ⊗ h) = ∑ᵢ dfᵢ ⊗ Dᵢ h`
in the coordinates `c` and `d(x ∧ η) = dx ∧ η + (-1)^p x ∧ dη` for `x ∈ Ωᵖ`; `O_X` acts on `H`
through `D_X` (`smul_eq`). `DR_X = DR_X(O_X)`.
See more: Bernstein, *Algebraic theory of D-modules*, §2.5, unnumbered.
See more: Mebkhout, *Une autre équivalence de catégories*, §1.2, unnumbered.
See more: Mebkhout, *Une équivalence de catégories*, §1, Notations.
Catalogue: rt-con-de-rham-complex-d-module. -/
structure DeRhamDModule (δ : DeRhamDifferential k A) (c : CoordinateSystem k A n)
    (H : Type u) [AddCommGroup H] [Module A H] [Module (diffOp k A) H] where
  smul_eq (a : A) (h : H) : a • h = (⟨a • 1, (diffOpAlong (AlgHom.id k A)).smul_mem a
    (diffOp k A).one_mem⟩ : diffOp k A) • h
  /-- The differential `d` on `Ω^•_{A/k} ⊗_A H`. -/
  d : ExteriorAlgebra A Ω[A⁄k] ⊗[A] H →ₗ[k] ExteriorAlgebra A Ω[A⁄k] ⊗[A] H
  d_one_tmul (h : H) : d (1 ⊗ₜ h) = ∑ i, ExteriorAlgebra.ι A (KaehlerDifferential.D k A (c.coord i))
    ⊗ₜ ((c.vectorField i).toDiffOp • h)
  d_smul (p : ℕ) (x : ExteriorAlgebra A Ω[A⁄k]) (hx : x ∈ ⋀[A]^p Ω[A⁄k])
    (η : ExteriorAlgebra A Ω[A⁄k] ⊗[A] H) : d (x • η) = δ.d x • η + (-1 : ℤ) ^ p • x • d η
  mapsTo (i : ℕ) : ∀ η ∈ LinearMap.range (_root_.TensorProduct.map (⋀[A]^i Ω[A⁄k]).subtype
    LinearMap.id), d η ∈ LinearMap.range (_root_.TensorProduct.map (⋀[A]^(i + 1) Ω[A⁄k]).subtype
      (LinearMap.id : H →ₗ[A] H))
  d_comp_d : d ∘ₗ d = 0

/-- The complex `DR_X(H)`: components `Ωⁱ ⊗_A H` (as the image of `⋀ⁱ_A Ω ⊗ H` in `Ω^• ⊗ H`).
See more: Bernstein, *Algebraic theory of D-modules*, §2.5, unnumbered.
See more: Mebkhout, *Une autre équivalence de catégories*, §1.2, unnumbered.
See more: Mebkhout, *Une équivalence de catégories*, §1, Notations.
Catalogue: rt-con-de-rham-complex-d-module. -/
def DeRhamDModule.complex {δ : DeRhamDifferential k A} {c : CoordinateSystem k A n}
    {H : Type u} [AddCommGroup H] [Module A H] [Module (diffOp k A) H] (D : DeRhamDModule δ c H) :
    CochainComplex (ModuleCat.{u} k) ℕ :=
  CochainComplex.of (fun i => ModuleCat.of k ((LinearMap.range (_root_.TensorProduct.map
      (⋀[A]^i Ω[A⁄k]).subtype (LinearMap.id : H →ₗ[A] H))).restrictScalars k))
    (fun i => ModuleCat.ofHom (D.d.restrict fun x hx => D.mapsTo i x hx))
    fun _ => ModuleCat.hom_ext <| LinearMap.ext fun x =>
      Subtype.ext (LinearMap.congr_fun D.d_comp_d x.1)

end Algebra

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {𝒟 : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- A `D_X`-module `V` (`ι : O_X → D_X`) is quasicoherent if its underlying `O_X`-module is.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §1, unnumbered, p. 77.
Catalogue: rt-def-quasicoherent-d-module. -/
def isQuasicoherentDModule (ι : X.ringCatSheaf ⟶ 𝒟) : ObjectProperty (SheafOfModules.{u} 𝒟) :=
  fun V => ((SheafOfModules.restrictScalars ι).obj V).IsQuasicoherent

/-- The category `M_qc(D_X)` of quasicoherent `D_X`-modules.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §1, unnumbered, p. 77.
Catalogue: rt-def-quasicoherent-d-module. -/
abbrev QCohDMod (ι : X.ringCatSheaf ⟶ 𝒟) := (isQuasicoherentDModule ι).FullSubcategory

end AlgebraicGeometry.Scheme

namespace Matrix

variable {R : Type u} [Ring R] {p q : Type*}

/-- The `D`-module `M = D^q / ∑ᵢ D·(∑ⱼ dᵢⱼ eⱼ)` of the system `∑ⱼ dᵢⱼ fⱼ = 0` (`i ∈ p`) in the
finitely many unknowns `fⱼ` (`j ∈ q`): the quotient of `D^q = (q → D)` by the left submodule
spanned by the rows of `d`.
See more: Bernstein, *Algebraic theory of D-modules*, §1.3, 'Analytic picture', unnumbered.
Catalogue: rt-con-d-module-attached-system-linear-differential-equations. -/
abbrev SystemModule [Finite q] (d : Matrix p q R) : Type _ :=
  (q → R) ⧸ Submodule.span R (Set.range d)

/-- The generator `eⱼ` of `SystemModule d`, standing for the unknown `fⱼ`.
See more: Bernstein, *Algebraic theory of D-modules*, §1.3, 'Analytic picture', unnumbered.
Catalogue: rt-con-d-module-attached-system-linear-differential-equations. -/
def systemModuleGen [DecidableEq q] [Finite q] (d : Matrix p q R) (j : q) : SystemModule d :=
  Submodule.Quotient.mk (Pi.single j 1)

/-- The system `∑ⱼ dᵢⱼ fⱼ = 0` (`i ∈ p`) as Mathlib's `Module.Relations`: the generators are
the unknowns `q`, the relations are the equations `p`, and relation `i` is the row `d i`.
See more: Bernstein, *Algebraic theory of D-modules*, §1.3, 'Analytic picture', unnumbered.
Catalogue: rt-con-d-module-attached-system-linear-differential-equations. -/
def relations [Finite q] (d : Matrix p q R) : Module.Relations R where
  G := q
  R := p
  relation i := Finsupp.equivFunOnFinite.symm (d i)

/-- `SystemModule d` is the module `(Matrix.relations d).Quotient` that Mathlib presents by the
generators `q` and the relations `d`: the identification `q → D ≃ q →₀ D` on the quotients. It
sends `systemModuleGen d j` to the class of `Finsupp.single j 1`.
See more: Bernstein, *Algebraic theory of D-modules*, §1.3, 'Analytic picture', unnumbered.
Catalogue: rt-con-d-module-attached-system-linear-differential-equations. -/
def systemModuleEquiv [Finite q] (d : Matrix p q R) :
    ((q → R) ⧸ Submodule.span R (Set.range d)) ≃ₗ[R] (relations d).Quotient :=
  Submodule.Quotient.equiv _ _ (Finsupp.linearEquivFunOnFinite R R q).symm <| by
    rw [Submodule.map_span]
    exact congrArg _ (Set.range_comp _ _).symm

end Matrix

namespace ModuleCat

variable {R : Type u} [Ring R]

/-- For any ring `R`: `Q ∈ R` acts on `Ext^i_R(F, R)` through the endomorphism `P ↦ PQ` of the
left module `R` (the second, right, structure of `R`): `α ↦ α ∘ (· Q)`. This is the untwisted
right action, given as a bare map for each `Q`: no additivity, action law or module structure is
stated here. It is not the left `D_X`-module `Ext^i_{D_X}(F, D_X^Ω)` that the source defines
(p. 23). That left module is the value of `Algebra.dualityCohomology`
(`Canon.AlgebraicGeometry.DModule.DirectImage`) at a formal adjoint; the two are built on
different `Ext` groups and no declaration relates them.
See more: Bernstein, *Algebraic theory of D-modules*, §5, unnumbered (p. 23).
Catalogue: rt-con-d-module-structure-ext-i-d-x. -/
def extRightAction (F : ModuleCat.{u} R) (i : ℕ) (Q : R) :
    Abelian.Ext F (ModuleCat.of R R) i → Abelian.Ext F (ModuleCat.of R R) i :=
  fun α => α.comp (Abelian.Ext.mk₀ (ModuleCat.ofHom (LinearMap.toSpanSingleton R R Q))) (add_zero i)

end ModuleCat

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Topology.LocallyConstant.Basic

noncomputable section

open scoped TensorProduct

namespace LieModule.Cohomology

variable (R : Type*) [CommRing R] (L : Type*) [LieRing L] [LieAlgebra R L]
  (M : Type*) [AddCommGroup M] [Module R M]

/-- The Lie bracket `(x, y) ↦ ⁅x, y⁆` as an alternating map of two arguments.
See more: beilinson-drinfeld-hitchin, §7.13.7, p. 340.
Catalogue: rt-def-chevalley-eilenberg-complex. -/
def bracketAlt : L [⋀^Fin 2]→ₗ[R] L where
  toFun v := ⁅v 0, v 1⁆
  map_update_add' v i x y := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Function.update_self, ne_eq,
      one_ne_zero, zero_ne_one, not_false_eq_true, Function.update_of_ne, add_lie, lie_add]
  map_update_smul' v i c x := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Function.update_self, ne_eq,
      one_ne_zero, zero_ne_one, not_false_eq_true, Function.update_of_ne, smul_lie, lie_smul]
  map_eq_zero_of_eq' v i j h hij := by
    fin_cases i <;> fin_cases j <;> simp_all only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ne_eq,
      not_true_eq_false, zero_ne_one, one_ne_zero, not_false_eq_true, lie_self]

/-- The Chevalley–Eilenberg differential `d : C^n(𝔤, M) → C^{n+1}(𝔤, M)` on alternating maps,
`(dc)(x₀,…,xₙ) = ∑ᵢ (-1)^i xᵢ·c(…x̂ᵢ…) + ∑_{i<j} (-1)^{i+j} c(⁅xᵢ,xⱼ⁆, …x̂ᵢ…x̂ⱼ…)`.
See more: beilinson-drinfeld-hitchin, §7.13.7, p. 340.
Catalogue: rt-def-chevalley-eilenberg-complex. -/
def alternatingDifferential [LieRingModule L M] [LieModule R L M] (n : ℕ) :
    (L [⋀^Fin n]→ₗ[R] M) →ₗ[R] L [⋀^Fin (n + 1)]→ₗ[R] M :=
  AlternatingMap.alternatizeUncurryFinLM ∘ₗ
    LinearMap.mk₂ R (fun c x => (LieModule.toEnd R L M x).compAlternatingMap c)
      (fun _ _ _ => by
        ext
        simp only [LinearMap.compAlternatingMap_add, AlternatingMap.add_apply,
          LinearMap.compAlternatingMap_apply, toEnd_apply_apply])
      (fun _ _ _ => by
        ext
        simp only [LinearMap.compAlternatingMap_smul, AlternatingMap.smul_apply,
          LinearMap.compAlternatingMap_apply, toEnd_apply_apply])
      (fun _ _ _ => by
        ext
        simp only [map_add, LinearMap.add_compAlternatingMap, AlternatingMap.add_apply,
          LinearMap.compAlternatingMap_apply, toEnd_apply_apply])
      (fun _ _ _ => by
        ext
        simp only [map_smul, LinearMap.smul_compAlternatingMap, AlternatingMap.smul_apply,
          LinearMap.compAlternatingMap_apply, toEnd_apply_apply]) +
  match n with
  | 0 => 0
  | m + 1 =>
    { toFun := fun c => -((TensorProduct.uncurry (RingHom.id R) L (⋀[R]^m L) M
          (exteriorPower.alternatingMapLinearEquiv.toLinearMap ∘ₗ c.curryLeft) ∘ₗ
            (TensorProduct.comm R _ _).toLinearMap).compAlternatingMap
          ((exteriorPower.ιMulti R m).domCoprod (bracketAlt R L))).domDomCongr finSumFinEquiv
      map_add' := fun c c' => by
        ext v
        simp only [AlternatingMap.curryLeft_add, LinearMap.comp_add, map_add, LinearMap.add_comp,
          LinearMap.add_compAlternatingMap, AlternatingMap.domDomCongr_add, neg_add_rev,
          AlternatingMap.add_apply, AlternatingMap.neg_apply, AlternatingMap.domDomCongr_apply,
          LinearMap.compAlternatingMap_apply, AlternatingMap.domCoprod_apply,
          _root_.sum_apply, map_sum, LinearMap.coe_comp, LinearEquiv.coe_coe,
          Function.comp_apply]
        abel
      map_smul' := fun r c => by
        ext v
        simp only [AlternatingMap.curryLeft_smul, LinearMap.comp_smul, map_smul,
          LinearMap.smul_comp, LinearMap.smul_compAlternatingMap, AlternatingMap.domDomCongr_smul,
          AlternatingMap.neg_apply, AlternatingMap.smul_apply, AlternatingMap.domDomCongr_apply,
          LinearMap.compAlternatingMap_apply, AlternatingMap.domCoprod_apply,
          _root_.sum_apply, map_sum, LinearMap.coe_comp, LinearEquiv.coe_coe,
          Function.comp_apply, RingHom.id_apply, smul_neg] }

/-- The cup product `C^p(𝔤, A) × C^q(𝔤, A) → C^{p+q}(𝔤, A)` for an algebra `A`: the shuffle product
`(a ∪ b)(x) = ∑_σ sgn σ · a(x_{σ(1…p)}) b(x_{σ(p+1…p+q)})`, making `Λ^•𝔤* ⊗ A` a graded algebra.
See more: beilinson-drinfeld-hitchin, §7.13.7, p. 340.
Catalogue: rt-def-chevalley-eilenberg-complex. -/
def cup {A : Type*} [Ring A] [Algebra R A] {p q : ℕ} (a : L [⋀^Fin p]→ₗ[R] A)
    (b : L [⋀^Fin q]→ₗ[R] A) : L [⋀^Fin (p + q)]→ₗ[R] A :=
  ((LinearMap.mul' R A).compAlternatingMap (a.domCoprod b)).domDomCongr finSumFinEquiv

/-- Continuous `n`-cochains of a topological Lie algebra with discrete coefficients: alternating
maps `c : 𝔤ⁿ → M` continuous for the product topology on `Fin n → 𝔤` and the discrete topology
on `M`, i.e. locally constant (`IsLocallyConstant.iff_continuous`). For Tate `𝔤` and `M = k`
they are the completed exterior powers of `𝔤*`, the graded pieces of `Ω_𝔤`.
See more: beilinson-drinfeld-hitchin, §7.13.26, unnumbered, p. 352.
Catalogue: rt-def-chevalley-eilenberg-cochain-complex-lie-algebra. -/
def continuousCochains [TopologicalSpace L] (n : ℕ) : Submodule R (L [⋀^Fin n]→ₗ[R] M) where
  carrier := {c | IsLocallyConstant c}
  add_mem' ha hb := IsLocallyConstant.add ha hb
  zero_mem' := IsLocallyConstant.zero
  smul_mem' r _ hc := IsLocallyConstant.comp hc (r • ·)

/-- The cohomological Chevalley complex `C^•_chev(𝔫)` of a Lie algebra with coefficients in the
trivial module `R` (for `𝔫 = ň_P^-`): `n`-cochains `𝔫 [⋀^Fin n]→ₗ[R] R`, differential
`alternatingDifferential`.
See more: Gaitsgory et al., *Proof of the geometric Langlands conjecture III*, §2.2.4.
Catalogue: rt-def-cohomological-chevalley-complex-lie-algebra-cohomology-nilra. -/
abbrev trivialCochain (n : ℕ) := L [⋀^Fin n]→ₗ[R] TrivialLieModule R L R

/-- The subcomplex `C^{>N}` of the `N`-step truncation: all of `C^k` for `k > N`, zero otherwise.
See more: Gaitsgory et al., *GLC II: Kac–Moody localization and the FLE*, §12.6.4, Equation (12.39).
Catalogue: rt-def-n-step-cohomological-chevalley-complex. -/
def truncation (N k : ℕ) : Submodule R (L [⋀^Fin k]→ₗ[R] M) := if N < k then ⊤ else ⊥

/-- The differential of the `N`-step cohomological Chevalley complex `C^•_chev(𝔤)_N = C / C^{>N}`,
induced by `alternatingDifferential` on the quotients.
See more: Gaitsgory et al., *GLC II: Kac–Moody localization and the FLE*, §12.6.4, Equation (12.39).
Catalogue: rt-def-n-step-cohomological-chevalley-complex. -/
def truncatedDifferential [LieRingModule L M] [LieModule R L M] (N k : ℕ) :
    ((L [⋀^Fin k]→ₗ[R] M) ⧸ truncation R L M N k) →ₗ[R]
      (L [⋀^Fin (k + 1)]→ₗ[R] M) ⧸ truncation R L M N (k + 1) :=
  (truncation R L M N k).mapQ _ (alternatingDifferential R L M k) (by
    unfold truncation
    split_ifs with h₁ h₂ <;> first
      | exact bot_le | exact le_of_eq (Submodule.comap_top _).symm | exact absurd h₁ (by omega))

/-- The operator on cochains induced by endomorphisms `τ` of `𝔤` and `D` of `M`:
`(Tc)(x₁,…,xₙ) = D(c(x)) + ∑ᵢ c(x₁,…,τxᵢ,…,xₙ)`, the derivation of `C^•(𝔤, M)` they generate.
See more: Frenkel, *Langlands correspondence for loop groups*, §5.6.3, p. 156, formula.
Catalogue: rt-con-superderivation-t-c. -/
def cochainDerivation (τ : L →ₗ[R] L) (D : M →ₗ[R] M) (n : ℕ) :
    (L [⋀^Fin n]→ₗ[R] M) →ₗ[R] L [⋀^Fin n]→ₗ[R] M :=
  LinearMap.compAlternatingMapₗ R D +
  match n with
  | 0 => 0
  | m + 1 => AlternatingMap.alternatizeUncurryFinLM ∘ₗ
      LinearMap.lcomp (S := R) (N := L [⋀^Fin m]→ₗ[R] M) τ ∘ₗ
      AlternatingMap.curryLeftLinearMap

end LieModule.Cohomology

namespace UniversalEnvelopingAlgebra

variable {R : Type*} [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]

/-- `𝔤` acts on the dual of `U(𝔤)` by right translation, `(y·φ)(u) = φ(u·ι y)`: the action of
which `Coind^𝔤_𝔟 R` is a submodule.
See more: Frenkel, *Langlands correspondence for loop groups*, §5.6, unnumbered formula
(immediately preceding Lemma 5.6.4).
Catalogue: rt-con-restricted-coinduced-module-coind-l-g-l-b. -/
abbrev instLieRingModuleDual :
    LieRingModule L (Module.Dual R (UniversalEnvelopingAlgebra R L)) where
  bracket y φ := φ ∘ₗ LinearMap.mulRight R (ι R y)
  add_lie x y φ := by
    ext u
    simp only [map_add, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply,
      mul_add, LinearMap.add_apply]
  lie_add x φ ψ := rfl
  leibniz_lie x y φ := by
    ext u
    have h : ι R ⁅x, y⁆ = ι R x * ι R y - ι R y * ι R x := by
      let _ := LieRing.ofAssociativeRing (A := UniversalEnvelopingAlgebra R L)
      exact (ι R).map_lie x y
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply,
      LinearMap.add_apply, h, mul_sub, map_sub, mul_assoc, sub_add_cancel]

attribute [local instance] instLieRingModuleDual

/-- The right-translation action of `𝔤` on `U(𝔤)*` is `R`-bilinear.
See more: Frenkel, *Langlands correspondence for loop groups*, §5.6, unnumbered formula
(immediately preceding Lemma 5.6.4).
Catalogue: rt-con-restricted-coinduced-module-coind-l-g-l-b. -/
abbrev instLieModuleDual : LieModule R L (Module.Dual R (UniversalEnvelopingAlgebra R L)) where
  smul_lie t x φ := by
    ext u
    change φ (u * ι R (t • x)) = t • φ (u * ι R x)
    rw [map_smul, mul_smul_comm, map_smul]
  lie_smul t x φ := rfl

end UniversalEnvelopingAlgebra

namespace LieSubalgebra

attribute [local instance] UniversalEnvelopingAlgebra.instLieRingModuleDual
  UniversalEnvelopingAlgebra.instLieModuleDual

variable {R : Type*} [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]

/-- The restricted coinduced module `Coind^𝔤_𝔟 R = Hom_{U(𝔟)}(U(𝔤), R)_res`: functionals on `U(𝔤)`
killing `𝔟·U(𝔤)` (left `U(𝔟)`-invariance, `𝔟` acting trivially on `R`) that are finite sums of
functionals supported on single summands `Vᵢ` of a direct-sum decomposition `U(𝔤) = ⨁ Vᵢ`
(`hV`). The underlying `R`-module; for compatible `V` it is the Lie submodule
`restrictedCoinducedLieSubmodule`.
See more: Frenkel, *Langlands correspondence for loop groups*, §5.6, unnumbered formula
(immediately preceding Lemma 5.6.4).
Catalogue: rt-con-restricted-coinduced-module-coind-l-g-l-b. -/
def restrictedCoinduced (B : LieSubalgebra R L) {ι : Type*} [DecidableEq ι]
    (V : ι → Submodule R (UniversalEnvelopingAlgebra R L)) (_hV : DirectSum.IsInternal V) :
    Submodule R (Module.Dual R (UniversalEnvelopingAlgebra R L)) :=
  (Submodule.span R {w | ∃ x ∈ B, ∃ u, w = UniversalEnvelopingAlgebra.ι R x * u}).dualAnnihilator ⊓
    ⨆ i, ⨅ (j) (_ : j ≠ i), (V j).dualAnnihilator

/-- `Coind^𝔤_𝔟 R` as a `𝔤`-module, `(y·φ)(u) = φ(u·ι y)`, for a decomposition `U(𝔤) = ⨁ Vᵢ`
compatible with right multiplication (`hcompat`: for each `y` and `i`, right multiplication by
`ι y` moves only finitely many `Vⱼ` off `⨆_{k ≠ i} V_k`, as for the source's PBW grading).
See more: Frenkel, *Langlands correspondence for loop groups*, §5.6, unnumbered formula
(immediately preceding Lemma 5.6.4).
Catalogue: rt-con-restricted-coinduced-module-coind-l-g-l-b. -/
def restrictedCoinducedLieSubmodule (B : LieSubalgebra R L) {ι : Type*} [DecidableEq ι]
    (V : ι → Submodule R (UniversalEnvelopingAlgebra R L)) (hV : DirectSum.IsInternal V)
    (hcompat : ∀ (y : L) (i : ι), {j | ¬ ∀ u ∈ V j,
      u * UniversalEnvelopingAlgebra.ι R y ∈ ⨆ (k) (_ : k ≠ i), V k}.Finite) :
    LieSubmodule R L (Module.Dual R (UniversalEnvelopingAlgebra R L)) where
  toSubmodule := B.restrictedCoinduced V hV
  lie_mem {y φ} hφ := by
    have hlie : ∀ ψ : Module.Dual R (UniversalEnvelopingAlgebra R L), ∀ u,
        ⁅y, ψ⁆ u = ψ (u * UniversalEnvelopingAlgebra.ι R y) := fun _ _ => rfl
    obtain ⟨hφ₁, hφ₂⟩ := Submodule.mem_inf.1 hφ
    refine Submodule.mem_inf.2 ⟨(Submodule.mem_dualAnnihilator _).2 fun w hw => ?_, ?_⟩
    · rw [hlie]
      refine (Submodule.mem_dualAnnihilator φ).1 hφ₁ _ ?_
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨b, hb, u, rfl⟩ := hx
        exact Submodule.subset_span ⟨b, hb, u * UniversalEnvelopingAlgebra.ι R y, mul_assoc _ _ _⟩
      | zero => rw [zero_mul]; exact zero_mem _
      | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz
      | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx
    have key : ∀ (F : Finset ι) (ψ : Module.Dual R (UniversalEnvelopingAlgebra R L)),
        (∀ j ∉ F, ψ ∈ (V j).dualAnnihilator) →
          ψ ∈ ⨆ i, ⨅ (j) (_ : j ≠ i), (V j).dualAnnihilator := by
      intro F ψ hψ
      let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap V) hV
      let p : ι → Module.Dual R (UniversalEnvelopingAlgebra R L) := fun j =>
        ψ ∘ₗ (V j).subtype ∘ₗ DirectSum.component R ι (fun j => V j) j ∘ₗ e.symm.toLinearMap
      have hp : ∀ j x, p j (e x) = ψ (x j) := fun j x => by
        simp only [p, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.symm_apply_apply, Submodule.subtype_apply]
        rfl
      have hpj : ∀ j, p j ∈ ⨅ (k) (_ : k ≠ j), (V k).dualAnnihilator := fun j => by
        simp only [Submodule.mem_iInf, Submodule.mem_dualAnnihilator]
        intro k hkj w hw
        have hw' : w = e (DirectSum.of (fun i => V i) k ⟨w, hw⟩) :=
          (DirectSum.coeLinearMap_of V k ⟨w, hw⟩).symm
        rw [hw', hp, DirectSum.of_eq_of_ne _ _ _ hkj.symm, Submodule.coe_zero, map_zero]
      have hsum : ψ = ∑ j ∈ F, p j := by
        ext u
        obtain ⟨x, rfl⟩ := e.surjective u
        rw [LinearMap.sum_apply]
        simp only [hp]
        induction x using DirectSum.induction_on with
        | zero => simp
        | of k b =>
          have hb : e (DirectSum.of (fun i => V i) k b) = b := DirectSum.coeLinearMap_of V k b
          rw [hb, Finset.sum_eq_single k (fun j _ hjk => by
            rw [DirectSum.of_eq_of_ne _ _ _ hjk, Submodule.coe_zero, map_zero])
            (fun hk => by rw [DirectSum.of_eq_same]; exact
              (Submodule.mem_dualAnnihilator ψ).1 (hψ k hk) _ b.2),
            DirectSum.of_eq_same]
        | add x z hx hz =>
          simp only [map_add, DirectSum.add_apply, Submodule.coe_add, hx, hz,
            Finset.sum_add_distrib]
      rw [hsum]
      exact Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem j (hpj j)
    refine Submodule.iSup_induction _ (motive := fun ψ => ⁅y, ψ⁆ ∈ _) hφ₂ (fun i ψ hψ => ?_)
      (by rw [lie_zero]; exact zero_mem _) (fun ψ χ hψ hχ => by rw [lie_add]; exact add_mem hψ hχ)
    have hψ' : ψ ∈ (⨆ (k) (_ : k ≠ i), V k).dualAnnihilator := by
      simpa only [Submodule.dualAnnihilator_iSup_eq] using hψ
    refine key (hcompat y i).toFinset _ fun j hj => (Submodule.mem_dualAnnihilator _).2 ?_
    intro u hu
    rw [hlie]
    have hj' : ∀ u ∈ V j, u * UniversalEnvelopingAlgebra.ι R y ∈ ⨆ (k) (_ : k ≠ i), V k := by
      simpa using hj
    exact (Submodule.mem_dualAnnihilator ψ).1 hψ' _ (hj' u hu)

end LieSubalgebra

namespace LieAlgebra.JetSpace

variable (R : Type*) [CommRing R] (C : Type*)

/-- `M_{𝔤,C} = R[y_{α,n}]_{α ∈ C, n ≥ 0}`, the ring of functions on the jet space `U[[t]]` of the
unipotent group `U ≅ 𝔸^C` (coordinate `y_{α,n}`: the `tⁿ`-coefficient of the `α`-th coordinate);
the source's generators are `a*_{α,n} = y_{α,-n}`, `n ≤ 0`.
See more: Frenkel, *Langlands correspondence for loop groups*, §5.6.3, p. 155, prose.
Catalogue: rt-con-ring-m-g-c-functions-jet-space-u-t-action-l-g. -/
abbrev coordinateRing : Type _ := MvPolynomial (C × ℕ) R

/-- An action of a Lie algebra `𝔤` (the source's `L₊𝔤`) on `M_{𝔤,C}` by derivations: the data of
the natural action on functions on `U[[t]]`.
See more: Frenkel, *Langlands correspondence for loop groups*, §5.6.3, p. 155, prose.
Catalogue: rt-con-ring-m-g-c-functions-jet-space-u-t-action-l-g. -/
structure Action (g : Type*) [LieRing g] [LieAlgebra R g] where
  /-- `x ↦` the derivation by which `x ∈ 𝔤` acts. -/
  toLieHom : g →ₗ⁅R⁆ Derivation R (coordinateRing R C) (coordinateRing R C)

/-- The jet translation `T` of `M_{𝔤,C}`, `T(y_{α,m}) = (m+1) y_{α,m+1}`: with
`a*_{α,n} = y_{α,-n}` (`n ≤ 0`, §5.3.3) this is `T(a*_{α,n}) = -(n-1) a*_{α,n-1}`, the
vertex-algebra translation `[T, a*_{α,n}] = -(n-1) a*_{α,n-1}` of §5.4 (`T a*_{α,0} = a*_{α,-1}`).
See more: Frenkel, *Langlands correspondence for loop groups*, §5.6.3, p. 156, formula.
Catalogue: rt-con-superderivation-t-c. -/
def translation : Derivation R (coordinateRing R C) (coordinateRing R C) :=
  MvPolynomial.mkDerivation R fun p => ((p.2 : R) + 1) • MvPolynomial.X (p.1, p.2 + 1)

/-- The superderivation `T` of `C^•(L₊𝔤, M_{𝔤,C})`, `L₊𝔤 = R[[t]] ⊗ 𝔤`: `translation` on
coefficients and `∂_t ⊗ id` on `L₊𝔤`, the transpose of `ψ*_{a,n} ↦ -(n-1) ψ*_{a,n-1}` (`n ≤ 0`,
`ψ*_{a,n}` dual to `J^a ⊗ t^{-n}`).
See more: Frenkel, *Langlands correspondence for loop groups*, §5.6.3, p. 156, formula.
Catalogue: rt-con-superderivation-t-c. -/
def superderivation (g : Type*) [LieRing g] [LieAlgebra R g] (n : ℕ) :
    ((PowerSeries R ⊗[R] g) [⋀^Fin n]→ₗ[R] coordinateRing R C) →ₗ[R]
      (PowerSeries R ⊗[R] g) [⋀^Fin n]→ₗ[R] coordinateRing R C :=
  LieModule.Cohomology.cochainDerivation R (PowerSeries R ⊗[R] g) (coordinateRing R C)
    (LinearMap.rTensor g (PowerSeries.derivative R).toLinearMap) (translation R C).toLinearMap n

end LieAlgebra.JetSpace

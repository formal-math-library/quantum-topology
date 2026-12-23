import Canon.RingTheory.Derivation.DifferentialOperator
import Canon.AlgebraicGeometry.DModule.OrderFiltration
import Canon.AlgebraicGeometry.DModule.GlobalSections

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [CommRing k] (X : Scheme.{u}) (ι : k →+* Γ(X, ⊤))

/-- The order filtration of `D_X` on sections over `U`: `D_X(m)(U)` is the additive subgroup of
the families `P ∈ D_X(U)` whose component on every affine open `W ⊆ U` is a differential operator
on `Γ(X, W)` of order `≤ m` (`diffOpOrderLT` at `m + 1`), so `D_X(0) = O_X`.
See more: Kashiwara, *The Riemann–Hilbert problem for holonomic systems*, §5.1, unnumbered.
See more: Mebkhout, *Une autre équivalence de catégories*, §1.1, unnumbered.
See more: Mebkhout, *Une équivalence de catégories*, §1, Notations.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §1, unnumbered (p. 60).
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, (349), §7.11.7.
Catalogue: rt-con-sheaf-differential-operators. -/
def diffOpFamiliesOrderLE (U : X.Opens) (m : ℕ) : AddSubgroup (diffOpFamilies X ι U) where
  carrier := {P | ∀ W, letI := sectionsAlgebra X ι W.1.1
    ∃ Q : Module.End k Γ(X, W.1.1),
      Q ∈ Algebra.diffOpOrderLT (AlgHom.id k Γ(X, W.1.1)) (m + 1) ∧ ∀ f, Q f = P.1 W f}
  zero_mem' W := letI := sectionsAlgebra X ι W.1.1; ⟨0, zero_mem _, fun _ => rfl⟩
  add_mem' {P P'} hP hP' W := by
    let := sectionsAlgebra X ι W.1.1
    obtain ⟨Q, hQ, eQ⟩ := hP W; obtain ⟨Q', hQ', eQ'⟩ := hP' W
    exact ⟨Q + Q', add_mem hQ hQ', fun f => by rw [LinearMap.add_apply, eQ, eQ']; rfl⟩
  neg_mem' {P} hP W := by
    let := sectionsAlgebra X ι W.1.1
    obtain ⟨Q, hQ, eQ⟩ := hP W
    exact ⟨-Q, neg_mem hQ, fun f => by rw [LinearMap.neg_apply, eQ]; rfl⟩

end AlgebraicGeometry.Scheme

namespace Algebra

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- Miličić's `γ(S)(f) = α(S(f ⊗ 1))` for a `k`-linear endomorphism `S` of `D_{X→Y}`: here
`f ⊗ 1 ∈ D_{X→Y}` is the operator `f · φ : B → A` (`φ` has order `0` along itself) and
`α : D_{X→Y} → O_X ≅ D_{X→Y}/φ*(J_Y)` is `P ↦ P(1)`; `k`-linear in `S`, with values in `End_k(O_X)`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §1, unnumbered, prose before
Theorem 1.2 (p. 98).
Catalogue: rt-con-morphism-c-dx-sheaves-filtered-rings. -/
def transferEval (φ : B →ₐ[k] A) : Module.End k (diffOpAlong φ) →ₗ[k] Module.End k A where
  toFun S :=
    { toFun := fun f => (S (f • (⟨φ.toLinearMap, Submodule.mem_iSup_of_mem 1 <|
        (mem_diffOpOrderLT_succ _ _ _).2 fun b => by
          rw [diffOpOrderLT_zero, Submodule.mem_bot]
          ext x
          simp only [diffOpCommutator, LinearMap.sub_apply, LinearMap.coe_comp,
            Function.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, map_mul,
            sub_self, LinearMap.zero_apply]⟩ : diffOpAlong φ))).1 1
      map_add' := fun f g => by rw [add_smul, map_add]; rfl
      map_smul' := fun c f => by rw [smul_assoc, map_smul]; rfl }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Miličić's `γ : C → D_X` on the differential endomorphisms `S` of the `O_X`-module `D_{X→Y}`:
`γ(S)(f) = α(S(f ⊗ 1))` is a differential operator on `X` of order at most that of `S`
(`[γ(S), a] = γ([S, a])`), so `γ` respects the order filtrations. Restricted to the subring `C` of
those `S` commuting with the right `D_Y`-action it is the source's `γ`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §1, unnumbered, prose before
Theorem 1.2 (p. 98).
Catalogue: rt-con-morphism-c-dx-sheaves-filtered-rings. -/
def transferEndToDiffOp (φ : B →ₐ[k] A) :
    Module.diffOp k A (diffOpAlong φ) →ₗ[k] diffOp k A where
  toFun S := ⟨transferEval φ S.1, by
    have hc (T T' : Module.End k (diffOpAlong φ)) (a : A) (h : ∀ P, T' P = T (a • P) - a • T P) :
        transferEval φ T' = diffOpCommutator (AlgHom.id k A) (transferEval φ T) a :=
      LinearMap.ext fun f => by simp [transferEval, diffOpCommutator, mul_smul, h]
    have key (n : ℕ) : ∀ T, T ∈ Module.diffOpOrderLT k A (diffOpAlong φ) n →
        transferEval φ T ∈ diffOpOrderLT (AlgHom.id k A) n := by
      induction n with
      | zero => intro T hT; rw [(Submodule.mem_bot k).1 hT, map_zero]; exact zero_mem _
      | succ n ih =>
        intro T hT
        refine (mem_diffOpOrderLT_succ _ _ _).2 fun a => ?_
        convert ih _ (hT a) using 1
        refine (hc T _ a ?_).symm
        exact fun _ => rfl
    obtain ⟨n, hn⟩ := S.2
    exact Submodule.mem_iSup_of_mem n (key n _ hn)⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

variable (k) in
/-- `D_I ⊆ D_X` for an ideal `I` of `O_X`: the differential operators `P` preserving every power,
`P(I^n) ⊆ I^n` for `n > 0`; a `k`-subalgebra of `End_k(O_X)` (the unit `I^0 = O_X` is no condition).
See more: Bezrukavnikov–Finkelberg–Ostrik, *Character D-modules via Drinfeld center of
Harish-Chandra bimodules*, §6, proof of Theorem 6.1.
Catalogue: rt-con-filtration-preserving-subsheaf-d-i-euler-vector-field. -/
def diffOpPreservingPowers (I : Ideal A) : Subalgebra k (Module.End k A) where
  carrier := {P | P ∈ diffOp k A ∧ ∀ n, 0 < n → ∀ x ∈ I ^ n, P x ∈ I ^ n}
  mul_mem' hP hQ := ⟨mul_mem hP.1 hQ.1, fun n hn x hx => hP.2 n hn _ (hQ.2 n hn x hx)⟩
  add_mem' hP hQ :=
    ⟨add_mem hP.1 hQ.1, fun n hn x hx => add_mem (hP.2 n hn x hx) (hQ.2 n hn x hx)⟩
  algebraMap_mem' c := ⟨(diffOp k A).algebraMap_mem c, fun n _ x hx => by
    rw [Module.algebraMap_end_apply]; exact Submodule.smul_of_tower_mem _ c hx⟩

variable (k) in
/-- The embedding `e : t → Γ(D_I)` of Bezrukavnikov–Finkelberg–Ostrik, for `I = ⨆ i, J i` the ideal
of the transversal intersection of the divisors `Z_i = V(J i)`, `i` in the vertex set of the Dynkin
diagram: a `k`-linear map whose values are vector fields (`k`-derivations of `O_X`, the
infinitesimal torus action) and commute (so it extends to `Sym(t)`), acting on the `i`-th line
subbundle of the conormal bundle `I/I²` (the image of `J i`) by the simple root `α i`:
`e(x) v ≡ α_i(x) v mod I²` for `v ∈ J i`.
See more: Bezrukavnikov–Finkelberg–Ostrik, *Character D-modules via Drinfeld center of
Harish-Chandra bimodules*, §6, proof of Theorem 6.1.
Catalogue: rt-con-filtration-preserving-subsheaf-d-i-euler-vector-field. -/
structure ConormalWeightEmbedding (t : Type*) [AddCommGroup t] [Module k t] {ι : Type*}
    (J : ι → Ideal A) (α : ι → Module.Dual k t) where
  /-- The linear map `e : t → Γ(D_I)`. -/
  toLinearMap : t →ₗ[k] diffOpPreservingPowers k (⨆ i, J i)
  /-- Each `e(x)` is a vector field: a `k`-derivation of `O_X`. -/
  isDerivation (x : t) : ∃ D : Derivation k A A, (toLinearMap x : Module.End k A) = D
  /-- The values of `e` commute, so `e` extends to `Sym(t) → Γ(D_I)`. -/
  commute (x y : t) : Commute (toLinearMap x) (toLinearMap y)
  /-- `e(x)` acts on the `i`-th line subbundle of `I/I²` by `α_i(x)`. -/
  sub_smul_mem (x : t) (i : ι) {v : A} (hv : v ∈ J i) :
    (toLinearMap x : Module.End k A) v - α i x • v ∈ (⨆ i, J i) ^ 2

variable {t ι : Type*} [AddCommGroup t] [Module k t] {J : ι → Ideal A} {α : ι → Module.Dual k t}

/-- The Euler vector field `E = e(ρ̌) ∈ Γ(D_I)`, `ρ̌ ∈ t` the half-sum of the positive coroots (so
`α_i(ρ̌) = 1` for every simple root and `E` acts on `I/I²` as the identity).
See more: Bezrukavnikov–Finkelberg–Ostrik, *Character D-modules via Drinfeld center of
Harish-Chandra bimodules*, §6, proof of Theorem 6.1.
Catalogue: rt-con-filtration-preserving-subsheaf-d-i-euler-vector-field. -/
def ConormalWeightEmbedding.eulerField (e : ConormalWeightEmbedding k t J α) (ρ : t) :
    diffOpPreservingPowers k (⨆ i, J i) :=
  e.toLinearMap ρ

end Algebra

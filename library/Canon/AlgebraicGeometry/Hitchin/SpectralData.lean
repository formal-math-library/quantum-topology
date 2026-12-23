import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.Tactic.Abel

noncomputable section

namespace AlgebraicGeometry.Cameral

variable {W : Type*} [Group W] {M : Type*} [AddCommGroup M] [DistribMulAction W M]

/-- The `W`-translate `w ⋆ L = w^*(L^w)` of an `ᴸT`-bundle: push-forward along `w` on `C̃` and
change of group along `w` on `ᴸT`.
See more: donagi-pantev-langlands-hitchin, §A.2, unnumbered, p. 71 (the norm map Nm).
Catalogue: rt-con-norm-map-nm-tors-c-l-t-tors-c-l-t. -/
def torusTransport (P : Type*) [AddCommGroup P] [DistribMulAction W P] :
    W →* AddMonoid.End (M →+ P) where
  toFun w := AddMonoidHom.mk' (fun L => AddMonoidHom.mk' (fun χ => w • L (w⁻¹ • χ))
    fun a b => by rw [smul_add, map_add, smul_add]) fun L L' => by
      ext; simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, smul_add]
  map_one' := by
    ext L χ; show (1 : W) • L ((1 : W)⁻¹ • χ) = L χ; rw [inv_one, one_smul, one_smul]
  map_mul' w w' := by
    ext L χ; show (w * w') • L ((w * w')⁻¹ • χ) = w • w' • L (w'⁻¹ • w⁻¹ • χ)
    rw [mul_inv_rev, mul_smul, mul_smul]

/-- `(w ⋆ L)(χ) = w_* L(w⁻¹χ)`.
See more: donagi-pantev-langlands-hitchin, §A.2, unnumbered, p. 71 (the norm map Nm).
Catalogue: rt-con-norm-map-nm-tors-c-l-t-tors-c-l-t. -/
@[simp]
lemma torusTransport_apply (P : Type*) [AddCommGroup P] [DistribMulAction W P] (w : W)
    (L : M →+ P) (χ : M) : torusTransport P w L χ = w • L (w⁻¹ • χ) := rfl

/-- The push-forward `μ_*(E)` of a line bundle along a cocharacter `μ`: `χ(μ_* E) = E^{⟨χ, μ⟩}`.
See more: donagi-pantev-langlands-hitchin, §4.5.1, unnumbered (formula (12)).
Catalogue: rt-con-w-equivariant-t-bundle-s-x. -/
def cocharPush {P : Type*} [AddCommGroup P] (μ : M →+ ℤ) : P →+ (M →+ P) :=
  AddMonoidHom.mk' (fun m => (zmultiplesHom P m).comp μ) fun m m' => by
    ext; simp only [AddMonoidHom.comp_apply, zmultiplesHom_apply, AddMonoidHom.add_apply, zsmul_add]

variable {P₁ P₀ : Type*} [AddCommGroup P₁] [AddCommGroup P₀] [DistribMulAction W P₁]
  [DistribMulAction W P₀] {X : Type*} [MulAction W X]

/-- `S^{λ,x̃} = ⊗_{w ∈ W} (wλ)_* 𝒪_C̃(w x̃)`, for `O(x̃) = 𝒪_C̃(x̃)` with `w_* 𝒪(x̃) = 𝒪(w x̃)`.
See more: donagi-pantev-langlands-hitchin, §4.5.1, unnumbered (formula (12)).
Catalogue: rt-con-w-equivariant-t-bundle-s-x. -/
def pointBundle [Fintype W] (O : X →[W] P₀) (μ : M →+ ℤ) (x : X) : M →+ P₀ :=
  ∑ w : W, cocharPush (μ.comp (AddMonoidHom.mk' (w⁻¹ • ·) (smul_add w⁻¹))) (O (w • x))

variable {A : Type*} [AddCommGroup A] {ι : Type*} {Q : ι → Type*} [∀ i, AddCommGroup (Q i)]
variable (W M P₁ P₀ A Q) in
/-- Line bundles on a cameral cover `C̃` in Deligne's model `d : P₁ → P₀`, with the reflections
`s_α`, roots `α`, coroots `α^∨`, restrictions `P₁ → Q_α = 𝒪(D^α)^×` and constants `ℂ^× → P₁`. The
reflections act on the characters by `s_α(χ) = χ - ⟨χ, α^∨⟩ α`. The divisor `D^α` is the fixed locus
of `s_α`, so that `s_α` does not change the restriction of an isomorphism to it. Constant
automorphisms are automorphisms of the trivial bundle (`d ∘ const = 0`) and are `W`-invariant
(constant functions on `C̃` are invariant under the deck transformations).
See more: donagi-pantev-langlands-hitchin, §A.2, unnumbered, p. 71 (the norm map Nm).
Catalogue: rt-con-norm-map-nm-tors-c-l-t-tors-c-l-t. -/
structure PicardDatum where
  /-- The differential `d : P₁ → P₀`. -/ d : P₁ →+ P₀
  d_smul (w : W) (κ : P₁) : d (w • κ) = w • d κ
  /-- The reflection `s_α`. -/ reflection : ι → W
  reflection_mul_self (i : ι) : reflection i * reflection i = 1
  /-- The root `α ∈ M`. -/ root : ι → M
  /-- The coroot `α^∨ ∈ Hom(M, ℤ)`. -/ coroot : ι → M →+ ℤ
  coroot_root (i : ι) : coroot i (root i) = 2
  reflection_smul (i : ι) (χ : M) : reflection i • χ = χ - coroot i χ • root i
  /-- Restriction of isomorphisms to `D^α`. -/ restrict (i : ι) : P₁ →+ Q i
  restrict_reflection_smul (i : ι) (κ : P₁) : restrict i (reflection i • κ) = restrict i κ
  /-- Constant automorphisms. -/ const : A →+ P₁
  d_const (a : A) : d (const a) = 0
  const_smul (w : W) (a : A) : w • const a = const a

variable (𝔇 : PicardDatum W M P₁ P₀ A Q)

/-- A spectral datum of type `(𝒪^×, 0)`: a `W`-equivariant `ᴸT`-bundle `(L, φ_w : w ⋆ L ≅ L)` with
framings `b_α` satisfying `[C]`: `φ_{s_α}|_{D^α} = -α^∨(b_α)`.
See more: donagi-pantev-langlands-hitchin, §A.2, unnumbered, p. 72.
Catalogue: rt-def-spectral-data-type. -/
structure EquivariantSpectralDatum where
  /-- The `ᴸT`-bundle `L`. -/ bundle : M →+ P₀
  /-- `φ_w : w ⋆ L ≅ L`. -/ equivariance : W → M →+ P₁
  equivariance_hom (w : W) : 𝔇.d.comp (equivariance w) + torusTransport P₀ w bundle = bundle
  equivariance_mul (w w' : W) :
    equivariance (w * w') = equivariance w + torusTransport P₁ w (equivariance w')
  /-- The framing `b_α`. -/ framing (i : ι) : Q i
  compatible (i : ι) :
    (𝔇.restrict i).comp (equivariance (𝔇.reflection i)) = -cocharPush (𝔇.coroot i) (framing i)

/-- `Nm(F)`: the average `⊗_{w ∈ W} w ⋆ F` with its tautological equivariance and framings.
See more: donagi-pantev-langlands-hitchin, §A.2, unnumbered, p. 71 (the norm map Nm).
Catalogue: rt-con-norm-map-nm-tors-c-l-t-tors-c-l-t. -/
def torusNorm [Fintype W] (F : M →+ P₀) : EquivariantSpectralDatum 𝔇 where
  bundle := ∑ w : W, torusTransport P₀ w F
  equivariance _ := 0
  equivariance_hom w := by
    rw [AddMonoidHom.comp_zero, zero_add, map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft w) _ _ fun w' => by
      simp only [Equiv.coe_mulLeft, map_mul, AddMonoid.End.coe_mul, Function.comp_apply]
  equivariance_mul _ _ := by simp only [map_zero, add_zero]
  framing _ := 0
  compatible _ := by simp only [AddMonoidHom.comp_zero, map_zero, neg_zero]

/-- `S^{μ,x̃} = Nm(μ(𝒪_C̃(x̃)))`.
See more: donagi-pantev-langlands-hitchin, §A.2, unnumbered, pp. 71-72.
Catalogue: rt-con-l-t-torsor-s-x-cameral-cover. -/
def normPointBundle [Fintype W] (O : X →[W] P₀) (μ : M →+ ℤ) (x : X) :
    EquivariantSpectralDatum 𝔇 :=
  torusNorm 𝔇 (cocharPush μ (O x))

/-- A compatible pair `(𝒮, S)`: a `Bun_{C̃,ᴸT}`-valued `W`-cocycle `S^w`,
`ϖ(w,w') : S^{ww'} ≅ S^w ⊗ w ⋆ S^{w'}`, and isomorphisms `S^{s_α}|_{D^α} ≅ α^∨(𝒮_α)`.
See more: donagi-pantev-langlands-hitchin, §A.2, unnumbered, p. 72.
Catalogue: rt-def-spectral-data-general-compatible-pair. -/
structure CompatiblePair where
  /-- `S^w`. -/ obj : W → M →+ P₀
  /-- `ϖ(w, w')`. -/ trans : W → W → M →+ P₁
  trans_hom (w w' : W) :
    𝔇.d.comp (trans w w') + obj (w * w') = obj w + torusTransport P₀ w (obj w')
  trans_assoc (a b c : W) :
    trans a b + trans (a * b) c = torusTransport P₁ a (trans b c) + trans a (b * c)
  /-- `S^{s_α}|_{D^α} ≅ α^∨(𝒮_α)`. -/ rootIso (i : ι) : M →+ Q i

variable {𝔇}

/-- `Aut_S(L) = {(w, i) : i : w ⋆ L ≅ L ⊗ S^w}`.
See more: donagi-pantev-langlands-hitchin, §A.1.2, p. 69, prose.
Catalogue: rt-con-group-r-twisted-automorphisms-aut-r-torus-bundle. -/
@[ext]
structure TwistedAut (S : CompatiblePair 𝔇) (L : M →+ P₀) where
  /-- The covered `w ∈ W`. -/ weyl : W
  /-- `i : w ⋆ L ≅ L ⊗ S^w`. -/ iso : M →+ P₁
  iso_hom : 𝔇.d.comp iso + torusTransport P₀ weyl L = L + S.obj weyl

variable {S : CompatiblePair 𝔇} {L : M →+ P₀} in
/-- `Aut_S(L)`: `(w, i)(w', i') = (ww', ϖ(w,w')⁻¹ ∘ (i ⊗ w ⋆ i'))`, unit `(1, ϖ(1,1))`.
See more: donagi-pantev-langlands-hitchin, §A.1.2, p. 69, prose.
Catalogue: rt-con-group-r-twisted-automorphisms-aut-r-torus-bundle. -/
instance : Group (TwistedAut S L) :=
  have hD (w : W) (φ : M →+ P₁) : 𝔇.d.comp (torusTransport P₁ w φ) =
      torusTransport P₀ w (𝔇.d.comp φ) := by
    ext; simp only [AddMonoidHom.comp_apply, torusTransport_apply, 𝔇.d_smul]
  have h11 : 𝔇.d.comp (S.trans 1 1) = S.obj 1 := by
    have h := S.trans_hom 1 1
    simp only [mul_one, map_one, AddMonoid.End.one_apply, add_left_inj] at h
    exact h
  letI : One (TwistedAut S L) :=
    ⟨⟨1, S.trans 1 1, by rw [h11, map_one, AddMonoid.End.one_apply, add_comm]⟩⟩
  letI : Mul (TwistedAut S L) := ⟨fun a b => ⟨a.weyl * b.weyl,
    a.iso + torusTransport P₁ a.weyl b.iso - S.trans a.weyl b.weyl, by
      rw [AddMonoidHom.comp_sub, AddMonoidHom.comp_add, hD, map_mul, AddMonoid.End.coe_mul,
        Function.comp_apply, eq_sub_of_add_eq a.iso_hom, eq_sub_of_add_eq b.iso_hom,
        eq_sub_of_add_eq (S.trans_hom _ _)]
      simp only [map_add, map_sub]; abel⟩⟩
  letI : Inv (TwistedAut S L) := ⟨fun a => ⟨a.weyl⁻¹,
    S.trans a.weyl⁻¹ a.weyl + S.trans 1 1 - torusTransport P₁ a.weyl⁻¹ a.iso, by
      have h := S.trans_hom a.weyl⁻¹ a.weyl
      rw [inv_mul_cancel] at h
      have hT : torusTransport P₀ a.weyl⁻¹ (torusTransport P₀ a.weyl L) = L := by
        ext; simp only [torusTransport_apply, inv_inv, inv_smul_smul]
      rw [AddMonoidHom.comp_sub, AddMonoidHom.comp_add, hD, h11, eq_sub_of_add_eq h,
        eq_sub_of_add_eq a.iso_hom]
      simp only [map_add, map_sub, hT]; abel⟩⟩
  Group.ofLeftAxioms
    (fun a b c => TwistedAut.ext (mul_assoc _ _ _) (by
      show a.iso + torusTransport P₁ a.weyl b.iso - S.trans a.weyl b.weyl +
          torusTransport P₁ (a.weyl * b.weyl) c.iso - S.trans (a.weyl * b.weyl) c.weyl =
        a.iso + torusTransport P₁ a.weyl (b.iso + torusTransport P₁ b.weyl c.iso -
          S.trans b.weyl c.weyl) - S.trans a.weyl (b.weyl * c.weyl)
      rw [eq_sub_of_add_eq' (S.trans_assoc _ _ _), map_mul]
      simp only [map_add, map_sub, AddMonoid.End.coe_mul, Function.comp_apply]; abel))
    (fun a => TwistedAut.ext (one_mul _) (by
      have h := S.trans_assoc 1 1 a.weyl
      simp only [one_mul, map_one, AddMonoid.End.one_apply, add_left_inj] at h
      show S.trans 1 1 + torusTransport P₁ 1 a.iso - S.trans 1 a.weyl = a.iso
      rw [h, map_one, AddMonoid.End.one_apply]; abel))
    (fun a => TwistedAut.ext (inv_mul_cancel _) (by
      show S.trans a.weyl⁻¹ a.weyl + S.trans 1 1 - torusTransport P₁ a.weyl⁻¹ a.iso +
        torusTransport P₁ a.weyl⁻¹ a.iso - S.trans a.weyl⁻¹ a.weyl = S.trans 1 1
      abel))

variable {S : CompatiblePair 𝔇} {L : M →+ P₀} in
/-- The inclusion `ᴸT → Aut_S(L)` of the complex `ᴸT → Aut_S(L) → W`: `t ↦ (1, ϖ(1,1) + t)`,
the constant automorphism `t` of `L` covering `1 ∈ W`.
See more: donagi-pantev-langlands-hitchin, §A.1.2, p. 69, prose.
Catalogue: rt-con-group-r-twisted-automorphisms-aut-r-torus-bundle. -/
def TwistedAut.torusHom : Multiplicative (M →+ A) →* TwistedAut S L where
  toFun t := ⟨1, S.trans 1 1 + 𝔇.const.comp (Multiplicative.toAdd t), by
    have h := S.trans_hom 1 1
    simp only [mul_one, map_one, AddMonoid.End.one_apply, add_left_inj] at h
    have hc : 𝔇.d.comp (𝔇.const.comp (Multiplicative.toAdd t)) = 0 := by
      ext; simp only [AddMonoidHom.comp_apply, 𝔇.d_const, AddMonoidHom.zero_apply]
    rw [AddMonoidHom.comp_add, h, hc, add_zero, map_one, AddMonoid.End.one_apply, add_comm]⟩
  map_one' := TwistedAut.ext rfl (by
    show S.trans 1 1 + 𝔇.const.comp (Multiplicative.toAdd 1) = S.trans 1 1
    rw [toAdd_one, AddMonoidHom.comp_zero, add_zero])
  map_mul' s t := TwistedAut.ext (mul_one 1).symm (by
    show S.trans 1 1 + 𝔇.const.comp (Multiplicative.toAdd (s * t)) =
      S.trans 1 1 + 𝔇.const.comp (Multiplicative.toAdd s) +
        torusTransport P₁ 1 (S.trans 1 1 + 𝔇.const.comp (Multiplicative.toAdd t)) - S.trans 1 1
    rw [toAdd_mul, map_one, AddMonoid.End.one_apply, AddMonoidHom.comp_add]
    abel)

variable {S : CompatiblePair 𝔇} {L : M →+ P₀} in
/-- The projection `Aut_S(L) → W`, `(w, i) ↦ w`, of the complex `ᴸT → Aut_S(L) → W`.
See more: donagi-pantev-langlands-hitchin, §A.1.2, p. 69, prose.
Catalogue: rt-con-group-r-twisted-automorphisms-aut-r-torus-bundle. -/
def TwistedAut.weylHom : TwistedAut S L →* W where
  toFun a := a.weyl
  map_one' := rfl
  map_mul' _ _ := rfl

variable {N : Type*} [Group N]
/-- A triple `(L, i, b)`: (bundle) an `ᴸT`-bundle `L`; (twist) `i : N(ᴸT) → Aut_S(L)` over
`ν : N(ᴸT) → W`, restricting along `τ : ᴸT → N(ᴸT)` to the inclusion `ᴸT → Aut_S(L)`
(`TwistedAut.torusHom`, so `ν ∘ τ = 1`); (framing) per simple root,
`b^α : α(L)|_{D^α} ≅ R^α|_{D^α} ⊗ (L^α)^{-1}` read at each point `n` of the `T^α`-torsor
`L_α = N(T^α) - T^α` (elements of `N` over `s_α`): `b(n) ∈ Q_α`, with the law
`b(τ(α^∨ c)·n) = b(n) - c` read through the coroot: `α^∨(b(τ(α^∨ c)·n)) = α^∨(b(n) - c)`.
The literal law is ill-defined when `α^∨` is 2-divisible in `X_*(ᴸT)` (`ᴸG = PGL₂`, the short
roots of `SO(2n+1)`): `c = -1` then has `α^∨(c) = 1`, and the law at `n' = n` would force
`c|_{D^α} = 1`, so no triple with non-empty `L_α` exists where restrict (const c) ≠ 0. The
source takes `T_α` in the universal cover `G_α ≅ SL₂(ℂ)` (p. 70), where
`α^∨` lifts to an isomorphism `ℂ^× → T_α`; that reading is not formed here. Neither law is
printed by the source; the pushed law is a repair.
See more: donagi-pantev-langlands-hitchin, Definition A.2, p. 70.
Catalogue: rt-def-lg-spectral-datum-type-bundle-twist-framing-conditions. -/
structure SpectralPreDatum (R : CompatiblePair 𝔇) (ν : N →* W)
    (τ : Multiplicative (M →+ A) →* N) (Lα : ∀ i, Set {n : N // ν n = 𝔇.reflection i}) where
  /-- The `ᴸT`-bundle `L`. -/ bundle : M →+ P₀
  /-- The twist `i`. -/ twist : N →* TwistedAut R bundle
  twist_weyl (n : N) : (twist n).weyl = ν n
  twist_torus (t : Multiplicative (M →+ A)) : twist (τ t) = TwistedAut.torusHom t
  /-- The framing `b^α(n)` at `n ∈ L_α`. -/ framing (i : ι) : Lα i → Q i
  framing_torsor (i : ι) (c : A) (n n' : Lα i)
    (h : n'.1.1 = τ (Multiplicative.ofAdd (cocharPush (𝔇.coroot i) c)) * n.1.1) :
    cocharPush (𝔇.coroot i) (framing i n') =
      cocharPush (𝔇.coroot i) (framing i n - 𝔇.restrict i (𝔇.const c))

/-- Condition `[C]`: for every simple root `α` and `n ∈ L_α` (elements of `N` over `s_α`),
`j(n, D^α) = i(n)|_{D^α} ∘ (S^{s_α}|_{D^α} ≅ α^∨(𝒮_α))` equals `-α^∨(b(n))`.
See more: donagi-pantev-langlands-hitchin, §A.1, unnumbered (compatibility condition [C],
continuing a definition begun on p. 70).
Catalogue: rt-def-compatibility-condition-c-l-g-spectral-data-type. -/
def SpectralPreDatum.Compatible {R : CompatiblePair 𝔇} {ν : N →* W}
    {τ : Multiplicative (M →+ A) →* N} {Lα : ∀ i, Set {n : N // ν n = 𝔇.reflection i}}
    (x : SpectralPreDatum R ν τ Lα) : Prop :=
  ∀ i, ∀ n : Lα i, (𝔇.restrict i).comp (x.twist n.1.1).iso + R.rootIso i =
    -cocharPush (𝔇.coroot i) (x.framing i n)

/-- A spectral datum for a compatible pair `(𝒮, S)`: a triple `(L, i, b)` with framings on
`L_α` (elements over the reflections `s_α`) satisfying `[C]`.
See more: donagi-pantev-langlands-hitchin, §A.2, unnumbered, p. 72.
Catalogue: rt-def-spectral-data-general-compatible-pair. -/
structure SpectralDatum (R : CompatiblePair 𝔇) (ν : N →* W) (τ : Multiplicative (M →+ A) →* N)
    (Lα : ∀ i, Set {n : N // ν n = 𝔇.reflection i}) extends SpectralPreDatum R ν τ Lα where
  compatible : toSpectralPreDatum.Compatible

/-- `Tens_{λ,x̃}`, lifted to `Bun_{ᴸT}(C̃)^D`: a character `c` of the isomorphism group
`Hom(M, P₁)` of `ᴸT`-bundles goes to `c ⊗ (κ ↦ λ(κ)_{x̃})`, the fibre at `x̃`
(`fibre x̃ : P₁ → ℂ^×`) along `λ ∈ X^*(ᴸT)`. The source's operator on `(ᴸHiggs_C̃)^D` is its
restriction to the subgroup of isomorphisms of spectral data (not formed here).
See more: donagi-pantev-langlands-hitchin, §4.3-4.4, unnumbered.
Catalogue: rt-con-tensorization-operators-tens-x-dual-higgs-gerbe. -/
def tensorization (fibre : X → P₁ →+ A) (χ : M) (x : X) : Equiv.Perm ((M →+ P₁) →+ A) :=
  Equiv.addRight (AddMonoidHom.mk' (fun κ => fibre x (κ χ)) fun κ κ' => by
    simp only [AddMonoidHom.add_apply, map_add])

end AlgebraicGeometry.Cameral
